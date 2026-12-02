import StationaryPH.Iteration.SecondFilter
import StationaryPH.Iteration.NamedPairs

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
variable {α : Type}

/-- Density in a poset ordered by reverse inclusion. -/
noncomputable def denseSubset (D U : α) : Fml α := allIn D fun i a =>
  exIn (i U) fun k b => isMem b (k (i D)) ⊓ isSubset (k a) b

theorem realize_denseSubset {W : Set ZFSet.{u}} (tr : Transitive W) (ρ : α → W) (D U : α) :
    (denseSubset D U).Realize ρ ↔ ∀ a ∈ (ρ D).1, ∃ b ∈ (ρ U).1, b ∈ (ρ D).1 ∧ a ⊆ b := by
  simp only [denseSubset,realize_allIn tr,realize_exIn tr,Language.Formula.realize_inf,
    realize_isMem,realize_isSubset tr,extend,Sum.elim_inl,Sum.elim_inr,exists_prop]

end Forcing.SetFormula

namespace Forcing.ForcedEmbedding
open Set FirstOrder SetFormula
universe u
noncomputable section
variable {S : Type u} [Preorder S] [OrderTop S] {κ : Cardinal.{u}} {W : Set ZFSet.{u}}
variable (j : ForcedEmbedding W κ S ⊤) {α : Type}

theorem holds_denseSubset (ρ : α → j.T) (D U : α) (s : S) :
    Holds j.T (denseSubset D U) ρ s ↔ ∀ (a : Name S) (t : S), t ≤ s → a.ForcesMem (ρ D).1 t →
      ∃ v ≤ t, ∃ b : Name S, b.ForcesMem (ρ D).1 v ∧ b.ForcesMem (ρ U).1 v ∧ a.ForcesSubset b v := by
  rw [denseSubset,allIn,holds_allSets]
  constructor
  · intro h a t ht hd
    obtain ⟨x,hx⟩ := j.local_member le_top (Name.forcesMem_mono le_top (ρ D).2) hd
    have h' := h x t ht (Name.forcesMem_congr (Name.forcesEq_symm hx) (Name.forcesEq_refl _ _) hd)
    obtain ⟨v,hv,b,hu,good⟩ := (holds_exIn ..).1 h' t le_rfl
    obtain ⟨hb,sub⟩ := (holds_inf ..).1 good
    have le := (j.holds_subset (addArg (addArg ρ x) b) le_top (.inl (.inr ())) (.inr ())).1 sub
    exact ⟨v,hv,b.1,hb,hu,Name.forcesSubset_trans (Name.forcesSubset_of_eq (Name.forcesEq_symm (Name.forcesEq_mono hv hx))) le⟩
  · intro h a t ht hd
    apply (holds_exIn ..).2
    intro q hq
    obtain ⟨v,hv,b,hb,hu,sub⟩ := h a.1 q (hq.trans ht) (Name.forcesMem_mono hq hd)
    obtain ⟨y,hy⟩ := j.local_member le_top (Name.forcesMem_mono le_top (ρ D).2) hb
    refine ⟨v,hv,y,Name.forcesMem_congr (Name.forcesEq_symm hy) (Name.forcesEq_refl _ _) hu,(holds_inf ..).2 ⟨?_,?_⟩⟩
    · exact Name.forcesMem_congr (Name.forcesEq_symm hy) (Name.forcesEq_refl _ _) hb
    · exact (j.holds_subset (addArg (addArg ρ a) y) le_top (.inl (.inr ())) (.inr ())).2
        (Name.forcesSubset_trans sub (Name.forcesSubset_of_eq (Name.forcesEq_symm hy)))

end
end Forcing.ForcedEmbedding

namespace Forcing.NameIteration
open Set FirstOrder SetFormula
universe u
noncomputable section
variable {S : Type u} [Preorder S] [OrderTop S] {κ : Cardinal.{u}} {W : Set ZFSet.{u}}
variable (j : ForcedEmbedding W κ S ⊤) (D : j.T) (m : Name S)

/-- Every dense set in the projected target meets the second generic filter. -/
theorem secondFilter_generic (hm : m.ForcesMem D.1 ⊤) :
    let π := firstProjection D.1 m
    ∀ (U : (π.embedding j).T) (q : Condition D.1 m),
      Holds (π.embedding j).T (denseSubset (0 : Fin 2) 1) ![π.inModel D,U] q →
      ∀ p ≤ q, ∃ t ≤ p, ∃ b : Name (Condition D.1 m), b.ForcesMem (secondFilter D.1 m) t ∧ b.ForcesMem U.1 t := by
  intro π U q dense p hp
  obtain ⟨v,hv,a,ha,he⟩ := π.member_locally j.target U.1 U.2 p le_top
  obtain ⟨A,hA⟩ := extend_local_name j.target ⊤ v.first j.seed a ha
  have eqA : U.1.ForcesEq (π.name A.1) v := Name.forcesEq_trans he (Name.forcesEq_symm ((π.eq_iff _ _ v).2 hA))
  let ρ : Fin 2 → j.T := ![D,A]
  let η : Fin 2 → (π.embedding j).T := ![π.inModel D,U]
  have eq (i) : (η i).1.ForcesEq ((π.inModel ∘ ρ) i).1 v := by
    fin_cases i
    · exact Name.forcesEq_refl _ _
    · exact eqA
  have d := (forces_congr (T := (π.embedding j).T) (denseSubset (0 : Fin 2) 1) η (π.inModel ∘ ρ)
    Fin.elim0 Fin.elim0 v eq (fun i => i.elim0)).1 (forces_mono _ _ _ _ (hv.trans hp) dense)
  have h := (π.holds_model j.seed _ ρ v).1 d
  obtain ⟨t,ht,b,hb,hu⟩ := secondFilter_meets D.1 m hm A.1 v.first ((j.holds_denseSubset ρ 0 1 v.first).1 h) v le_rfl
  exact ⟨t,ht.trans hv,b,hb,Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_symm (Name.forcesEq_mono ht eqA)) hu⟩

end
end Forcing.NameIteration
