import StationaryPH.Levy.Bounded
import StationaryPH.Levy.Embedding

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {κ ν : Cardinal.{u}} {M : Set ZFSet.{u}}
local notation "Vκ" => κ.ord.toType
local notation "vκ" => (ordinalValue (K := Vκ))
local notation "Tκ" => hereditarySets M Vκ

theorem hereditary_of_small (modM : ZFCMinus M) (hk : ℵ₀ ≤ κ) (hd : ordinalSet κ ∈ M)
    {a : ZFSet.{u}} (ha : a ∈ M) (hs : size a < κ) (h : ∀ x ∈ a, x ∈ Tκ) : a ∈ Tκ := by
  obtain ⟨o,ho,e,hg⟩ := modM.wellOrder ⟨a,ha⟩
  let g := graph (fun i : o.1.toSet => i.1) (fun i => (e i).1)
  have hgM : g ∈ M := hg
  have hsize : size o.1 = size a := mk_congr (((equivShrink _).symm.trans e).trans (equivShrink _))
  have hok := mem_of_ordinal_of_size_lt ho (hsize ▸ hs)
  let F := Enumeration.elements modM (hereditarySets_transitive (hereditary_carrier modM hk hd) hok)
  let w := fun i => valueAt g (groundElement o.1 i)
  let B : Enumeration M vκ w := F.map modM (.app (.param hgM) .input)
  have eval (i : Shrink.{u} o.1.toSet) : w i = (e ((equivShrink _).symm i)).1 :=
    valueAt_graph Subtype.val_injective ((equivShrink _).symm i)
  have hr : ZFSet.range w = a := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_range]
    refine ⟨fun ⟨i,hi⟩ => hi ▸ eval i ▸ (e ((equivShrink _).symm i)).2,?_⟩
    intro hz
    let i := e.symm ⟨z,hz⟩
    exact ⟨equivShrink _ i,(eval _).trans (by simp [i])⟩
  rw [← hr]
  exact B.hereditary_range modM hk hd (fun i => eval i ▸ h _ (e ((equivShrink _).symm i)).2)

private theorem stage_mem (modM : ZFCMinus M) {P a : ZFSet.{u}} (hP : P ∈ M)
    (hd : ordinalSet ν ∈ M) (ha : a ∈ M) : stage P ν a ∈ M := by
  let ρ : Bool → M := fun i => if i then ⟨a,ha⟩ else ⟨_,hd⟩
  let φ := validF (Sum.inr false) (Sum.inr false) (Sum.inr true) (Sum.inl ())
  exact modM.sep_mem modM.transitive φ ρ hP _ (fun _ _ => realize_validF modM _ _ _ _ _ rfl)

private def stageF {α : Type} (d P a s : α) : Fml α :=
  allSets fun i p => (isMem p (i s)).iff (isMem p (i P) ⊓ validF (i d) (i d) (i a) p)

private theorem realize_stageF (modM : ZFCMinus M) {α : Type} (ρ : α → M) (d P a s : α)
    (hd : (ρ d).1 = ordinalSet ν) : (stageF d P a s).Realize ρ ↔ (ρ s).1 = stage (ρ P).1 ν (ρ a).1 := by
  rw [stageF,realize_allSets]
  simp only [Language.Formula.realize_iff,Language.Formula.realize_inf,realize_isMem]
  have elementary (p : M) := realize_validF modM (extend ρ p) (Sum.inl d) (Sum.inl d) (Sum.inl a) (Sum.inr ()) hd
  simp only [extend,Sum.elim_inl,Sum.elim_inr,hd] at elementary
  constructor
  · intro H
    apply ext_on (fun _ => modM.transitive (ρ s).2) (fun _ hz => modM.transitive (ρ P).2 (ZFSet.mem_sep.1 hz).1)
    intro p
    exact (H p).trans ((and_congr_right (fun _ => elementary p)).trans ZFSet.mem_sep.symm)
  · intro H p
    exact ((iff_of_eq (congrArg (fun z => p.1 ∈ z) H)).trans ZFSet.mem_sep).trans (and_congr_right (fun _ => (elementary p).symm))

/-- The union of the bounded stages has hereditary size ≤κ in the model. -/
theorem hereditary_of_stages (modM : ZFCMinus M) (hk : κ.IsRegular) (hlt : ν < κ)
    (hd : ordinalSet κ ∈ M) {P : ZFSet.{u}} (hP : P ∈ M)
    (hv : ∀ p ∈ P, Valid ν (ordinalSet ν) (ordinalSet κ) p)
    (hs : ∀ a ∈ ordinalSet κ, size (stage P ν a) < κ) : P ∈ Tκ := by
  have hn := mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal ν) ((size_ordinalSet ν).trans_lt hlt)
  have hν := modM.transitive hd hn
  have hkH := hereditary_carrier modM hk.1 hd
  have hbH := hereditary_product modM hk.1 hd
    (hereditary_product modM hk.1 hd hkH (hereditarySets_transitive hkH hn)) hkH
  have hpH (p : ZFSet.{u}) (hp : p ∈ P) : p ∈ Tκ := by
    apply hereditary_of_subset modM hbH (modM.transitive hP hp)
    intro z hz
    obtain ⟨a,ha,_,i,hi,b,hb,rfl⟩ := (hv p hp).entry z hz
    exact (tag_mem_block hi ((ordinalSet_isOrdinal κ).mem_trans hb ha)).2 ha
  have stages (a : ZFSet.{u}) (ha : a ∈ ordinalSet κ) : stage P ν a ∈ Tκ :=
    hereditary_of_small modM hk.1 hd (stage_mem modM hP hν (modM.transitive hd ha))
      (hs a ha) (fun p hp => hpH p (ZFSet.mem_sep.1 hp).1)
  let φ : Fml (Unit ⊕ (Unit ⊕ Bool)) := stageF (.inr (.inr false)) (.inr (.inr true)) (.inl ()) (.inr (.inl ()))
  let ρ : Bool → M := fun b => if b then ⟨_,hP⟩ else ⟨_,hν⟩
  have hφ (x y : M) : φ.Realize (relationEnv x y ρ) ↔ y.1 = stage P ν x.1 :=
    realize_stageF modM _ _ _ _ _ rfl
  obtain ⟨g,hg,hs⟩ := modM.uniformize φ ρ ⟨_,hd⟩ (fun x _ => ⟨⟨_,stage_mem modM hP hν x.2⟩,(hφ _ _).2 rfl⟩)
  let A := graph Subtype.val (fun i => (g i).1)
  let S (i : Vκ) := stage P ν (vκ i)
  let i' (i : Vκ) : (ordinalSet κ).toSet := ⟨vκ i,ZFSet.mem_range.2 ⟨i,rfl⟩⟩
  have he (i : Vκ) : valueAt A (vκ i) = S i :=
    (valueAt_graph (f := fun i => (g i).1) Subtype.val_injective (i' i)).trans ((hφ _ _).1 (hs (i' i)))
  have t : Term M vκ S := by
    have H : Term M vκ (fun i => valueAt A (vκ i)) := .app (.param hg) .input
    simpa only [he] using H
  have hsH := ((Enumeration.identity modM hd).map modM t).hereditary_range modM hk.1 hd
    (fun i => stages _ (ZFSet.mem_range.2 ⟨i,rfl⟩))
  apply hereditary_of_subset modM (hereditary_union modM hk.1 hd hsH) hP
  intro p hp
  obtain ⟨a,ha,hb⟩ := (hv p hp).bounded hk hlt
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 ha
  exact ZFSet.mem_sUnion.2 ⟨S i,ZFSet.mem_range.2 ⟨i,rfl⟩,ZFSet.mem_sep.2 ⟨hp,hb⟩⟩

/-- At an inaccessible κ, every internal set of conditions of Coll(ν,<κ) is in H(κ⁺) of the model. -/
theorem hereditary_conditions (modM : ZFCMinus M) (hk : κ.IsInaccessible) (hlt : ν < κ)
    (hd : ordinalSet κ ∈ M) {P : ZFSet.{u}} (hP : P ∈ M)
    (hv : ∀ p ∈ P, Valid ν (ordinalSet ν) (ordinalSet κ) p) : P ∈ Tκ :=
  hereditary_of_stages modM hk.2.1 hlt hd hP hv (fun _ ha => size_stage_lt hk hlt ha P)


namespace Embedding
variable {N : Set ZFSet.{u}} (E : Embedding ν κ M N)

include E in
theorem hereditary_ground (hk : κ.IsInaccessible) :
    ground (ν := ν) (κ := κ) ∈ hereditarySets M Vκ ∧ ground (ν := ν) (κ := κ) ∈ hereditarySets N Vκ := by
  have hv (p : ZFSet.{u}) (hp : p ∈ ground (ν := ν) (κ := κ)) := (mem_carrier.1 hp).2
  exact ⟨hereditary_conditions E.source hk E.lt E.kappa_mem E.ground_mem hv,
    hereditary_conditions E.target hk E.lt E.cut.middle_mem E.ground_mem_target hv⟩

end Embedding
end
end Levy
