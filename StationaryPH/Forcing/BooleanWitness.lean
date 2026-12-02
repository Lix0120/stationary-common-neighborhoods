import StationaryPH.Forcing.CheckedForcing

namespace Forcing
open Set FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {P Q R : Type u} [Preorder P] [Preorder Q] [Preorder R]

namespace Name

theorem dense_check_eq [OrderTop R] {a : Name R} {D : ZFSet.{u}} {s : R}
    (h : a.ForcesMem (check D) s) : ∀ t ≤ s, ∃ r ≤ t, ∃ y ∈ D, a.ForcesEq (check y) r := by
  rw [check_eq D] at h
  intro t ht
  obtain ⟨q,hq,i,_,he⟩ := h t ht
  exact ⟨q,hq,_,((equivShrink D.toSet).symm i).2,he⟩

end Name

namespace PartialProduct
variable (A : PartialProduct M P Q R) {α : Type}

def assertion (φ : Fml α) (a : α → internalNames M A.r) : LowerSet R :=
  ⟨{s | Holds (internalNames M A.r) φ a s},fun _ _ h => forces_mono _ φ a Fin.elim0 h⟩

theorem assertion_internal (φ : Fml α) (a : α → internalNames M A.r) : subsetCode A.r (A.assertion φ a) ∈ M := by
  let env : α ⊕ Bool → M := Sum.elim (fun i => ⟨(a i).1.code A.r,(a i).2⟩) (Bool.rec ⟨ZFSet.range A.r,A.pR.carrier⟩ ⟨orderCode A.r,A.pR.order⟩)
  let f (i : α) : Unit ⊕ (α ⊕ Bool) := .inr (.inl i)
  apply A.pR.subset_mem_of_formula A.model (forcingFormula φ f Fin.elim0 (.inr (.inr false)) (.inr (.inr true)) (.inl ())) env
  intro s
  exact realize_forcingFormula A.hr A.model A.pR φ _ _ _ _ _ _ rfl rfl a Fin.elim0 s (fun _ => rfl) (fun i => i.elim0) rfl

def positive (φ : Fml α) (a : α → internalNames M A.r) : Prop := ∃ s, (A.π s).1 ∈ A.G ∧ s ∈ A.assertion φ a

theorem project_ne_bot {D : LowerSet R} : A.project D ≠ ⊥ ↔ ∃ s ∈ D, (A.π s).1 ∈ A.G := by
  change (¬ A.project D = ⊥) ↔ _
  rw [RegularOpen.eq_bot_iff]; push_neg
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨t,_,p,hp,hD⟩ := (mem_regularize _ _).1 hq q le_rfl
    exact ⟨_,hD,by simpa using hp⟩
  · rintro ⟨s,hs,hG⟩
    exact ⟨_,A.section_le hG hs⟩

theorem assertion_positive (φ : Fml α) (a : α → internalNames M A.r) :
    A.project (A.assertion φ a) ≠ ⊥ ↔ A.positive φ a := by
  rw [A.project_ne_bot]; exact exists_congr fun _ => and_comm

variable [OrderTop R]

/-- A witness forced to be in a checked set has a checked value on a dense set of product conditions. -/
theorem checked_witness_below (b : α) (F : Body α) (a : α → internalNames M A.r) {D : M}
    (he : (a b).1 = check D.1) {s : R} (hs : (A.π s).1 ∈ A.G)
    (H : Holds (internalNames M A.r) (exIn b F) a s) (q : Q) (hq : q ≤ (A.π s).2) :
    ∃ t ≤ s, (A.π t).1 ∈ A.G ∧ (A.π t).2 ≤ q ∧ ∃ x : M, x.1 ∈ D.1 ∧
      Holds (internalNames M A.r) (F Sum.inl (.inr ())) (addArg a (A.pR.checkInternal A.model x)) t := by
  let φ := F Sum.inl (.inr ())
  let E := {t | ∃ x : M, x.1 ∈ D.1 ∧ Holds (internalNames M A.r) φ (addArg a (A.pR.checkInternal A.model x)) t}
  have hE := checkedWitnesses_mem A.pR A.model A.hr φ a D
  have hd (t : R) (ht : t ≤ s) : ∃ r ≤ t, r ∈ E := by
    obtain ⟨u,hu,x,hx,hφ⟩ := (holds_exIn b F a s).1 H t ht
    rw [he] at hx
    obtain ⟨r,hr,z,hz,heq⟩ := Name.dense_check_eq hx u le_rfl
    let y : M := ⟨z,A.model.transitive D.2 hz⟩
    have hargs (i : α ⊕ Unit) : ((addArg a x) i).1.ForcesEq ((addArg a (A.pR.checkInternal A.model y)) i).1 r := by
      rcases i with i | ⟨⟩
      exacts [Name.forcesEq_refl _ _,heq]
    exact ⟨r,hr.trans hu,y,hz,(forces_congr φ _ _ Fin.elim0 Fin.elim0 r hargs (fun i => i.elim0)).1 (forces_mono _ φ _ _ hr hφ)⟩
  obtain ⟨t,ht,H',hG,htq⟩ := A.project_dense hE s hs hd q hq
  exact ⟨t,ht,hG,htq,H'⟩

end PartialProduct
end
end Forcing
