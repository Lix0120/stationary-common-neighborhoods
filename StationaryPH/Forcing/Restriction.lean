import StationaryPH.Forcing.Atomic
import Mathlib.SetTheory.Cardinal.Arithmetic

namespace Forcing

open Set Cardinal
universe u
variable {P K : Type u} [Preorder P] [OrderTop P]

/-- Forcing membership of a checked element agrees with the dense set of its tags. -/
theorem SubsetName.forces_iff_mem (a : SubsetName P K) {v : K → ZFSet.{u}}
    (hv : Function.Injective v) (x : K) (p : P) :
    a.Forces p x ↔ Name.ForcesMem (check (v x)) (a.toName v) p := by
  constructor
  · intro h q hq
    obtain ⟨r,hr,t,ht,hxt⟩ := h q hq
    exact ⟨r,hr,⟨(x,t),hxt⟩,ht,Name.forcesEq_refl _ _⟩
  · intro h q hq
    obtain ⟨r,hr,⟨⟨y,t⟩,hyt⟩,ht,he⟩ := h q hq
    have hxy : x = y := hv ((Name.forcesEq_check_iff _ _ _).mp he)
    exact ⟨r,hr,t,ht,hxy.symm ▸ hyt⟩

/-- Formula (3.1) for the ground elements indexed by v. -/
def niceRestriction (τ : Name P) (v : K → ZFSet.{u}) : SubsetName P K :=
  {a | Name.ForcesMem (check (v a.1)) τ a.2}

noncomputable def groundElement (S : ZFSet.{u}) (j : Shrink.{u} S.toSet) : ZFSet.{u} :=
  ((equivShrink S.toSet).symm j).val

/-- For any name z, the name (3.1) forces z ∈ τ ∩ check S exactly when both memberships hold. -/
theorem forcesMem_restriction (τ : Name P) (S : ZFSet.{u}) (z : Name P) (p : P) :
    Name.ForcesMem z ((niceRestriction τ (groundElement S)).toName (groundElement S)) p ↔
      Name.ForcesMem z τ p ∧ Name.ForcesMem z (check S) p := by
  constructor
  · intro h
    constructor
    · apply Name.forcesMem_of_dense
      intro q hq
      obtain ⟨r,hr,⟨⟨i,t⟩,hit⟩,ht,he⟩ := h q hq
      exact ⟨r,hr,Name.forcesMem_congr (Name.forcesEq_symm he) (Name.forcesEq_refl τ r)
        (Name.forcesMem_mono ht hit)⟩
    · rw [check_eq S]
      intro q hq
      obtain ⟨r,hr,⟨⟨i,t⟩,_⟩,_,he⟩ := h q hq
      exact ⟨r,hr,i,le_top,he⟩
  · rintro ⟨hτ,hS⟩
    rw [check_eq S] at hS
    intro q hq
    obtain ⟨r,hr,i,_,hi⟩ := hS q hq
    have ht : (i,r) ∈ niceRestriction τ (groundElement S) :=
      Name.forcesMem_congr hi (Name.forcesEq_refl τ r) (Name.forcesMem_mono (hr.trans hq) hτ)
    exact ⟨r,hr,⟨(i,r),ht⟩,le_rfl,hi⟩

omit [Preorder P] [OrderTop P] in
/-- The number of possible codes in (3.1) is at most 2^κ. -/
theorem card_subsetNames_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hK : #K ≤ κ) (hP : #P ≤ κ) :
    #(SubsetName P K) ≤ 2 ^ κ := by
  rw [SubsetName, Cardinal.mk_set, Cardinal.mk_prod]
  simp only [Cardinal.lift_id]
  exact Cardinal.power_le_power_left (by simp) ((mul_le_mul' hK hP).trans_eq (mul_eq_self hκ))

/-- Forcing the bounded formula x ⊆ y. -/
def Name.ForcesSubset (x y : Name P) (p : P) : Prop :=
  ∀ z q, q ≤ p → Name.ForcesMem z x q → Name.ForcesMem z y q

theorem forcesSubset_check_left (S : ZFSet.{u}) (τ : Name P) (p : P) :
    Name.ForcesSubset (check S) τ p ↔ ∀ x ∈ S, Name.ForcesMem (check x) τ p := by
  constructor
  · intro h x hx
    exact h _ p le_rfl ((Name.forcesMem_check_iff _ _ _).mpr hx)
  · intro h z q hq hmem
    rw [check_eq S] at hmem
    apply Name.forcesMem_of_dense
    intro r hr
    obtain ⟨t,ht,i,_,he⟩ := hmem r hr
    have hm := h _ ((equivShrink S.toSet).symm i).property
    exact ⟨t,ht,Name.forcesMem_congr (Name.forcesEq_symm he) (Name.forcesEq_refl τ t)
      (Name.forcesMem_mono ((ht.trans hr).trans hq) hm)⟩

end Forcing
