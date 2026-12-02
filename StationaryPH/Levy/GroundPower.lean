import StationaryPH.Levy.Hereditary
import StationaryPH.Levy.Successor

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {ν κ : Cardinal.{u}}

/-- The power set computed in V. -/
def powerIn (V : Set ZFSet.{u}) (a : ZFSet.{u}) := (ZFSet.powerset a).sep (· ∈ V)

@[simp] theorem mem_powerIn {a x : ZFSet.{u}} : x ∈ powerIn V a ↔ x ⊆ a ∧ x ∈ V := by
  simp only [powerIn,ZFSet.mem_sep,ZFSet.mem_powerset]

def HasPowerSet (V : Set ZFSet.{u}) := ∀ a ∈ V, powerIn V a ∈ V

/-- In V each power set of an ordinal below κ is covered by an ordinal below κ. -/
def StrongLimitIn (V : Set ZFSet.{u}) (κ : Cardinal.{u}) :=
  ∀ a ∈ ordinalSet κ, ∃ b ∈ ordinalSet κ, ∃ r ∈ V, Surjection r b (powerIn V a)

theorem strongLimitIn_of_inaccessible (v : ZFCMinus V) (pw : HasPowerSet V)
    (hk : κ.IsInaccessible) (hd : ordinalSet κ ∈ V) : StrongLimitIn V κ := by
  intro a ha
  have ham := v.transitive hd ha
  let s := powerIn V a
  have hs : s ∈ V := pw a ham
  obtain ⟨o,ho,e,hg⟩ := v.wellOrder ⟨s,hs⟩
  let g := graph (fun i : o.1.toSet => i.1) (fun i => (e i).1)
  have he : size o.1 = size s := mk_congr (((equivShrink _).symm.trans e).trans (equivShrink _))
  have sub : s ⊆ ZFSet.powerset a := fun _ h => ZFSet.mem_powerset.2 (mem_powerIn.1 h).1
  have hs' := (size_mono sub).trans_lt ((size_powerset_le a).trans_lt (hk.2.2.two_power_lt (size_lt_of_mem ha)))
  refine ⟨o.1,mem_of_ordinal_of_size_lt ho (he ▸ hs'),g,hg,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hz
    exact ZFSet.pair_mem_prod.2 ⟨i.2,(e i).2⟩
  · intro k x y hx hy
    obtain ⟨i,hi,ex⟩ := pair_mem_graph.1 hx
    obtain ⟨j,hj,ey⟩ := pair_mem_graph.1 hy
    have eij : i = j := Subtype.ext (hi.trans hj.symm)
    exact ex.symm.trans (eij ▸ ey)
  · intro i hi
    let k : o.1.toSet := ⟨i,hi⟩
    exact ⟨_,(e k).2,pair_mem_graph.2 ⟨k,rfl,rfl⟩⟩
  · intro x hx
    let i := e.symm ⟨x,hx⟩
    exact ⟨_,i.2,pair_mem_graph.2 ⟨i,rfl,by simp [i]⟩⟩

theorem StrongLimitIn.power_small (H : StrongLimitIn V κ) (v : ZFCMinus V) {x : ZFSet.{u}}
    (hx : x ∈ V) (hs : size x < κ) : size (powerIn V x) < κ := by
  obtain ⟨o,ho,e,hg⟩ := v.wellOrder ⟨x,hx⟩
  let g := graph (fun i : o.1.toSet => i.1) (fun i => (e i).1)
  have hgV : g ∈ V := hg
  have eqs : size o.1 = size x := mk_congr (((equivShrink _).symm.trans e).trans (equivShrink _))
  obtain ⟨b,hb,r,_,hr⟩ := H o.1 (mem_of_ordinal_of_size_lt ho (eqs ▸ hs))
  let f (s : (powerIn V x).toSet) : (powerIn V o.1).toSet :=
    ⟨preimageAlong o.1 g s.1,mem_powerIn.2 ⟨fun _ h => (mem_preimageAlong _ _ _ _).1 h |>.1,
      preimageAlong_mem_model v.separationReplacement o.2 hgV (mem_powerIn.1 s.2).2⟩⟩
  have iff_mem (s : (powerIn V x).toSet) (i : o.1.toSet) : i.1 ∈ (f s).1 ↔ (e i).1 ∈ s.1 := by
    change i.1 ∈ preimageAlong o.1 g s.1 ↔ _
    rw [mem_preimageAlong, valueAt_graph Subtype.val_injective i]
    exact and_iff_right i.2
  have inj : Function.Injective f := by
    intro s t h
    apply Subtype.ext
    apply ZFSet.ext; intro y
    by_cases hy : y ∈ x
    · let i := e.symm ⟨y,hy⟩
      have eq : (e i).1 = y := by simp [i]
      rw [← eq,← iff_mem s i,← iff_mem t i,h]
    · exact ⟨fun h => (hy ((mem_powerIn.1 s.2).1 h)).elim,fun h => (hy ((mem_powerIn.1 t.2).1 h)).elim⟩
  exact (mk_le_of_injective ((equivShrink _).injective.comp (inj.comp (equivShrink _).symm.injective))).trans_lt
    (hr.size_le.trans_lt (size_lt_of_mem hb))

/-- Power Set and Separation in V give its set of collapse conditions. -/
theorem carrier_mem (v : ZFCMinus V) (pw : HasPowerSet V) (hd : ordinalSet ν ∈ V)
    {l h : ZFSet.{u}} (hl : l ∈ V) (hh : h ∈ V) : carrier V ν l h ∈ V := by
  let b := block ν h (ZFSet.sUnion h)
  have hb : b ∈ V := v.prod_mem (v.prod_mem hh hd) (v.union_mem hh)
  have eq : carrier V ν l h = (powerIn V b).sep (Valid ν l h) := by
    apply ZFSet.ext; intro p
    rw [mem_carrier,ZFSet.mem_sep,mem_powerIn]
    refine ⟨fun ⟨hm,hv⟩ => ⟨⟨?_,hm⟩,hv⟩,fun h => ⟨h.1.2,h.2⟩⟩
    intro z hz
    obtain ⟨a,ha,_,i,hi,y,hy,rfl⟩ := hv.entry _ hz
    exact (tag_mem_block hi (ZFSet.mem_sUnion_of_mem hy ha)).2 ha
  rw [eq]
  exact v.sep_mem v.transitive (validF (.inr (0 : Fin 3)) (.inr 1) (.inr 2) (.inl ()))
    ![⟨_,hd⟩,⟨_,hl⟩,⟨_,hh⟩] (pw b hb) _ (fun _ _ => realize_validF v _ _ _ _ _ rfl)

theorem stage_small_in (v : ZFCMinus V) (H : StrongLimitIn V κ) (hk : ℵ₀ ≤ κ) (hlt : ν < κ)
    (hd : ordinalSet κ ∈ V) {P : ZFSet.{u}} (hP : P ∈ V) {a : ZFSet.{u}} (ha : a ∈ ordinalSet κ) :
    size (stage P ν a) < κ := by
  have hν := v.transitive hd (mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal ν) ((size_ordinalSet ν).trans_lt hlt))
  have hv := v.transitive hd ha
  have small := size_lt_of_mem ha
  have h₁ := (size_product_le a (ordinalSet ν)).trans_lt (mul_lt_of_lt hk small ((size_ordinalSet ν).trans_lt hlt))
  apply lt_of_le_of_lt (size_mono (b := powerIn V (block ν a a)) ?_)
    (H.power_small v (v.prod_mem (v.prod_mem hv hν) hv) ((size_product_le _ _).trans_lt (mul_lt_of_lt hk h₁ small)))
  intro p hp
  refine mem_powerIn.2 ⟨?_,v.transitive hP (ZFSet.mem_sep.1 hp).1⟩
  intro z hz
  obtain ⟨b,hb,_,i,hi,c,hc,rfl⟩ := (ZFSet.mem_sep.1 hp).2.entry _ hz
  exact (tag_mem_block hi (((ordinalSet_isOrdinal κ).mem ha).mem_trans hc hb)).2 hb

theorem hereditary_conditions_in (v : ZFCMinus V) (H : StrongLimitIn V κ) (hk : κ.IsRegular)
    (hlt : ν < κ) (hd : ordinalSet κ ∈ V) {P : ZFSet.{u}} (hP : P ∈ V)
    (hv : ∀ p ∈ P, Valid ν (ordinalSet ν) (ordinalSet κ) p) : P ∈ hereditarySets V κ.ord.toType :=
  hereditary_of_stages v hk hlt hd hP hv (fun _ ha => stage_small_in v H hk.1 hlt hd hP ha)

end
end Levy
