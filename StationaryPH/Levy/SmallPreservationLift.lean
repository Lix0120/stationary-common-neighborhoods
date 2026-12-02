import StationaryPH.Levy.HereditaryLT
import StationaryPH.Levy.WeakCompactExtension

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V M N : Set ZFSet.{u}} {κ Λ : Cardinal.{u}}

/-- An elementary embedding with critical point Λ fixes every hereditarily smaller set. -/
theorem fixed_of_hereditaryLT (m : ZFCMinus M) (n : ZFCMinus N) (j : M ↪ₑ[setLanguage] N)
    (hfix : ∀ y ∈ ordinalSet Λ, Elementary.map j y = y)
    {a : ZFSet.{u}} (h : HereditarilyLT Λ a) (ha : a ∈ M) : Elementary.map j a = a := by
  induction a using ZFSet.inductionOn with
  | h a ih =>
    obtain ⟨o,ho,e,hg⟩ := m.wellOrder ⟨a,ha⟩
    let g := graph (fun i : o.1.toSet => i.1) (fun i => (e i).1)
    have hgM : g ∈ M := hg
    have card : size o.1 = size a := mk_congr (((equivShrink _).symm.trans e).trans (equivShrink _))
    have hok : o.1 ∈ ordinalSet Λ := mem_of_ordinal_of_size_lt ho (card ▸ h.self)
    have fixed (x : a.toSet) : Elementary.map j x.1 = x.1 :=
      ih x.1 x.2 (h.mem x.2) (m.transitive ha x.2)
    let φ : Fml (Fin 3) := allIn 2 fun i z => exIn (i 0) fun k ξ => isValue (k z) (k (i 1)) ξ
    have formula {T : Set ZFSet.{u}} (t : Transitive T) (ρ : Fin 3 → T) :
        φ.Realize ρ ↔ ∀ z ∈ (ρ 2).1, ∃ ξ ∈ (ρ 0).1, z = valueAt (ρ 1).1 ξ := by
      simp only [φ,realize_allIn t,realize_exIn t,realize_isValue t,extend,Sum.elim_inl,Sum.elim_inr,exists_prop]
    let ρ : Fin 3 → M := ![o,⟨g,hgM⟩,⟨a,ha⟩]
    have cov := (formula n.transitive (j ∘ ρ)).1 ((j.map_formula _ ρ).2 ((formula m.transitive ρ).2 (by
      intro z hz
      let i := e.symm ⟨z,hz⟩
      exact ⟨i.1,i.2,(congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)).symm.trans (valueAt_graph (f := fun i => (e i).1) Subtype.val_injective i).symm⟩)))
    rw [Elementary.map_val j ha]
    apply ZFSet.ext; intro z
    constructor
    · intro hz
      obtain ⟨b,hb,hz'⟩ := cov z hz
      change b ∈ (j o).1 at hb
      rw [← Elementary.map_val j o.2,hfix o.1 hok] at hb
      let i : o.1.toSet := ⟨b,hb⟩
      have eq := Elementary.map_valueAt j m.separationReplacement n.separationReplacement hgM (m.transitive o.2 hb)
      change Elementary.map j (valueAt g i.1) = _ at eq
      rw [valueAt_graph Subtype.val_injective i,fixed,hfix b ((ordinalSet_isOrdinal Λ).mem_trans hb hok),Elementary.map_val j hgM] at eq
      exact (hz'.trans eq.symm).symm ▸ (e i).2
    · intro hz
      let x : M := ⟨z,m.transitive ha hz⟩
      let θ : Bool → M := Bool.rec x ⟨a,ha⟩
      have hv : (j x).1 = z := (Elementary.map_val j x.2).symm.trans (fixed ⟨z,hz⟩)
      exact hv ▸ (realize_isMem (j ∘ θ) false true).1 ((j.map_formula _ θ).2 ((realize_isMem θ false true).2 hz))

/-- An elementary embedding with critical point Λ fixes H(κ⁺) pointwise for κ < Λ. -/
theorem fixed_of_hereditary (m : ZFCMinus M) (n : ZFCMinus N) (j : M ↪ₑ[setLanguage] N)
    (hlt : κ < Λ) (hfix : ∀ y ∈ ordinalSet Λ, Elementary.map j y = y)
    {a : ZFSet.{u}} (h : Hereditary V (vertex κ) a) (ha : a ∈ M) : Elementary.map j a = a :=
  fixed_of_hereditaryLT m n j hfix (.of_hereditary hlt h) ha

variable {P : Type u} [Preorder P] {w : P → ZFSet.{u}} {G : Set P}

/-- The small forcing, its order, and every condition are fixed by j. The same filter gives the lift. -/
def lift_hereditaryLT (m : ZFCMinus M) (n : ZFCMinus N)
    (j : M ↪ₑ[setLanguage] N) (hfix : ∀ y ∈ ordinalSet Λ, Elementary.map j y = y)
    (hu : ℵ₀ ≤ Λ) (pM : PosetIn M w) (hs : HereditarilyLT Λ (ZFSet.range w))
    (hw : Function.Injective w) (mV : M ⊆ V) (nV : N ⊆ V) (gen : GenericOver V w G) :
    GenericLift j w w G G := by
  have fix {a : ZFSet.{u}} (ha : a ∈ M) (h : HereditarilyLT Λ a) :
      (j ⟨a,ha⟩).1 = a := (Elementary.map_val j ha).symm.trans (fixed_of_hereditaryLT m n j hfix h ha)
  have hc := fix pM.carrier hs
  have ho := fix pM.order (hs.order hu)
  have hp (q : P) := fix (pM.conditions q) (hs.mem (ZFSet.mem_range.2 ⟨q,rfl⟩))
  let pN : PosetIn N w := ⟨fun q => hp q ▸ (j ⟨_,pM.conditions q⟩).2,
    hc ▸ (j ⟨_,pM.carrier⟩).2,ho ▸ (j ⟨_,pM.order⟩).2⟩
  exact GenericLift.ofGenerics pM pN j m n hc id hp ho hw hw
    ⟨gen.up,gen.dir,fun D hD => gen.meets D (mV hD)⟩
    ⟨gen.up,gen.dir,fun D hD => gen.meets D (nV hD)⟩ (fun _ h => h)

def lift_small (_v : ZFCMinus V) (m : ZFCMinus M) (n : ZFCMinus N)
    (j : M ↪ₑ[setLanguage] N) (hfix : ∀ y ∈ ordinalSet Λ, Elementary.map j y = y)
    (hk : ℵ₀ ≤ κ) (hlt : κ < Λ) (_hκ : ordinalSet κ ∈ V)
    (_pV : PosetIn V w) (pM : PosetIn M w) (hs : Hereditary V (vertex κ) (ZFSet.range w))
    (hw : Function.Injective w) (mV : M ⊆ V) (nV : N ⊆ V) (gen : GenericOver V w G) :
    GenericLift j w w G G :=
  lift_hereditaryLT m n j hfix (hk.trans hlt.le) pM (.of_hereditary hlt hs) hw mV nV gen

/-- Each ground weak compactness model containing the first forcing has a lift of its normal ultrapower. -/
theorem WeakCompactModel.lift_hereditaryLT (W : WeakCompactModel V Λ)
    (v : ZFCMinus V) (hu : ℵ₀ < Λ) (pM : PosetIn W.carrier.toSet w) (hw : Function.Injective w)
    (hs : HereditarilyLT Λ (ZFSet.range w)) (gen : GenericOver V w G) :
    ∃ wf : WellFounded W.U.rel, Nonempty (GenericLift (normalEmbedding W.model W.kappa_mem W.U wf) w w G G) := by
  have h₁ : ℵ₁ ≤ Λ := succ_aleph0 ▸ Order.succ_le_of_lt hu
  have wf := GroundUltrapower.wellFounded W.model W.kappa_mem W.U v W.mem_ground W.ultrafilter_mem hu
    (fun δ hd => W.closed δ (hd.trans_le (ord_le_ord.2 h₁))) W.complete
  let N := normalUltrapower W.model W.kappa_mem W.U wf
  let j := normalEmbedding W.model W.kappa_mem W.U wf
  have t : Transitive (target N) := target_transitive N
  have seed := t (j ⟨_,W.kappa_mem⟩).2 (normalEmbedding_moved W.model W.kappa_mem W.U wf)
  have hω := omega_mem_ordinalSet hu
  change ZFSet.omega ∈ ZFSet.range (vertex Λ) at hω
  rw [range_eq_subsetCode] at hω
  have n := W.model.ofElementary j t (t seed hω)
  apply Exists.intro wf
  refine ⟨Levy.lift_hereditaryLT W.model n j ?_ hu.le pM hs hw (fun _ ha => v.transitive W.mem_ground ha)
    (GroundUltrapower.target_subset W.model W.kappa_mem W.U v W.mem_ground W.ultrafilter_mem wf) gen⟩
  intro y hy
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hy
  have hi := W.model.transitive W.kappa_mem (mem_subsetCode.2 ⟨i,trivial,rfl⟩)
  exact (Elementary.map_val j hi).trans (normalEmbedding_fixed W.model W.kappa_mem W.U wf i hi)

theorem WeakCompactModel.lift_small (W : WeakCompactModel V Λ)
    (v : ZFCMinus V) (hu : ℵ₀ < Λ) (_hk : ℵ₀ ≤ κ) (hlt : κ < Λ) (_hκ : ordinalSet κ ∈ V)
    (_pV : PosetIn V w) (pM : PosetIn W.carrier.toSet w) (hw : Function.Injective w)
    (hs : Hereditary V (vertex κ) (ZFSet.range w)) (gen : GenericOver V w G) :
    ∃ wf : WellFounded W.U.rel, Nonempty (GenericLift (normalEmbedding W.model W.kappa_mem W.U wf) w w G G) :=
  W.lift_hereditaryLT v hu pM hw (.of_hereditary hlt hs) gen

end
end Levy
