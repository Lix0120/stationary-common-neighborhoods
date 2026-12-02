import StationaryPH.Forcing.HereditaryOperations
import StationaryPH.Forcing.OrdinalCover

namespace Forcing.SetFormula
open Set Cardinal FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {κ : Cardinal.{u}}
local notation "Vκ" => κ.ord.toType
local notation "vκ" => (ordinalValue (K := Vκ))
local notation "Dκ" => ZFSet.range vκ
local notation "Tκ" => hereditarySets M Vκ

private abbrev base (m : ZFCMinus M) (x : Tκ) : M := ⟨x.1,hereditarySets_subset m x.2⟩

private theorem relF (modM : ZFCMinus M) {α δ : Type} (φ : Fml δ) (ρ : α → M) (a : δ → α)
    (d : α) (hd : (ρ d).1 = Dκ) (f : δ → Tκ) (hf : ∀ i, (ρ (a i)).1 = (f i).1) :
    (hereditaryFormula φ a Fin.elim0 d).Realize ρ ↔ φ.Realize f := by
  have h := realize_hereditaryFormula modM φ ρ a Fin.elim0 d hd f Fin.elim0 hf (fun i => i.elim0)
  rwa [Language.Formula.boundedFormula_realize_eq_realize] at h

theorem hereditary_separation (modM : ZFCMinus M) (hd : Dκ ∈ M) : Separation Tκ := by
  constructor
  intro α φ ρ A
  let θ : α ⊕ Unit → M := Sum.elim (base modM ∘ ρ) (fun _ => ⟨Dκ,hd⟩)
  let d : Unit ⊕ (α ⊕ Unit) := .inr (.inr ())
  let a : Unit ⊕ α → Unit ⊕ (α ⊕ Unit) := Sum.map id Sum.inl
  let ψ := hereditaryFormula φ a Fin.elim0 d
  have sem (x : Tκ) : ψ.Realize (Sum.elim (fun _ => base modM x) θ) ↔ φ.Realize (Sum.elim (fun _ => x) ρ) :=
    relF modM φ _ a d rfl _ (by rintro (⟨⟩ | i) <;> rfl)
  obtain ⟨s,hs⟩ := modM.separate ψ θ (base modM A)
  have hsub : s.1 ⊆ A.1 := fun _ hz => ((hs ⟨_,modM.transitive s.2 hz⟩).1 hz).1
  refine ⟨⟨s.1,hereditary_of_subset modM A.2 s.2 hsub⟩,?_⟩
  exact fun x => (hs (base modM x)).trans (and_congr_right (fun _ => sem x))

theorem hereditary_collection (modM : ZFCMinus M) (hκ : ℵ₀ ≤ κ) (hd : Dκ ∈ M) : Collection Tκ := by
  constructor
  intro α φ ρ A total
  let θ : α ⊕ Unit → M := Sum.elim (base modM ∘ ρ) (fun _ => ⟨Dκ,hd⟩)
  let d : Unit ⊕ (Unit ⊕ (α ⊕ Unit)) := .inr (.inr (.inr ()))
  let y : Unit ⊕ (Unit ⊕ (α ⊕ Unit)) := .inr (.inl ())
  let a : Unit ⊕ (Unit ⊕ α) → Unit ⊕ (Unit ⊕ (α ⊕ Unit)) := Sum.map id (Sum.map id Sum.inl)
  let ψ := isHereditary d y ⊓ hereditaryFormula φ a Fin.elim0 d
  have sem (x b : Tκ) : (hereditaryFormula φ a Fin.elim0 d).Realize (relationEnv (base modM x) (base modM b) θ) ↔
      φ.Realize (relationEnv x b ρ) := relF modM φ _ a d rfl _ (by rintro (⟨⟩ | (⟨⟩ | i)) <;> rfl)
  have hmem (x b : M) : (isHereditary d y).Realize (relationEnv x b θ) ↔ b.1 ∈ Tκ :=
    realize_isHereditary modM _ _ _ rfl
  obtain ⟨f,hg,hf⟩ := modM.uniformize ψ θ (base modM A) (by
    intro x hx
    let x' : Tκ := ⟨x.1,hereditarySets_transitive A.2 hx⟩
    obtain ⟨b,hb⟩ := total x' hx
    exact ⟨base modM b,Language.Formula.realize_inf.2 ⟨(hmem x _).2 b.2,(sem x' b).2 hb⟩⟩)
  let B (i : Shrink.{u} A.1.toSet) := (f ((equivShrink A.1.toSet).symm i)).1
  let E := Enumeration.elements modM A.2
  have ht : Term M (groundElement A.1) B := by
    let g := graph Subtype.val (fun x => (f x).1)
    have eqn (i : Shrink.{u} A.1.toSet) : valueAt g (groundElement A.1 i) = B i :=
      valueAt_graph Subtype.val_injective ((equivShrink A.1.toSet).symm i)
    have h : Term M (groundElement A.1) (fun i => valueAt g (groundElement A.1 i)) := .app (.param hg) .input
    simpa only [eqn] using h
  have small (i : A.1.toSet) : (f i).1 ∈ Tκ := (hmem _ _).1 (Language.Formula.realize_inf.1 (hf i)).1
  have hB := (E.map modM ht).hereditary_range modM hκ hd (fun i => small ((equivShrink A.1.toSet).symm i))
  refine ⟨⟨ZFSet.range B,hB⟩,?_⟩
  intro x hx
  let i : A.1.toSet := ⟨x.1,hx⟩
  let b : Tκ := ⟨(f i).1,small i⟩
  refine ⟨b,ZFSet.mem_range.2 ⟨equivShrink A.1.toSet i,by simp [B,b]⟩,?_⟩
  exact (sem x b).1 (Language.Formula.realize_inf.1 (hf i)).2

/-- The ground model's H(κ⁺) satisfies ZFC⁻ with Collection and ordinal enumerations. -/
theorem hereditary_model (modM : ZFCMinus M) (hκ : ℵ₀ ≤ κ) (hd : Dκ ∈ M) : ZFCMinus Tκ := by
  have hk := hereditary_carrier modM hκ hd
  have zf : ZFMinus Tκ :=
    { toSeparation := hereditary_separation modM hd, toCollection := hereditary_collection modM hκ hd,
      transitive := hereditarySets_transitive,
      empty_mem := hereditary_of_subset modM hk modM.empty_mem (ZFSet.empty_subset _),
      pair_mem := hereditary_pair modM hκ hd, union_mem := hereditary_union modM hκ hd,
      infinity := hereditary_of_subset modM hk modM.infinity (omega_subset_carrier hκ) }
  refine ⟨zf,?_⟩
  intro A
  let f := groundElement A.1
  let E := Enumeration.elements modM A.2
  let g := graph (vκ ∘ E.index) f
  have hprod := hereditary_product modM hκ hd hk A.2
  have hg : g ∈ Tκ := hereditary_of_subset modM hprod E.graph_mem (by
    intro z hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hz
    exact ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_range.2 ⟨E.index i,rfl⟩,((equivShrink A.1.toSet).symm i).2⟩)
  apply zf.wellOrder_of_cover A ⟨Dκ,hk⟩ ⟨g,hg⟩
  · simpa only [range_eq_subsetCode] using (carrier_isOrdinal (K := Vκ))
  · intro z a b h₁ h₂
    obtain ⟨i,hi,rfl⟩ := pair_mem_graph.1 h₁
    obtain ⟨j,hj,rfl⟩ := pair_mem_graph.1 h₂
    exact congrArg f ((ordinalValue_injective.comp E.index.injective) (hi.trans hj.symm))
  · intro x hx
    let i := equivShrink A.1.toSet ⟨x,hx⟩
    exact ⟨vκ (E.index i),ZFSet.mem_range.2 ⟨_,rfl⟩,pair_mem_graph.2 ⟨i,rfl,by simp [f,groundElement,i]⟩⟩

end
end Forcing.SetFormula
