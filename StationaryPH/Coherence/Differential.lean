import StationaryPH.Coherence.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Module

namespace Coherence

open Set
universe u v
variable {A : Type v} [AddCommGroup A]

private def alt {n : ℕ} (f : Fin n → A) := ∑ i, ((-1 : ℤ)^i.val) • f i

private theorem alt_succ {n : ℕ} (f : Fin (n+1) → A) :
    alt f = f 0 - alt (fun j => f j.succ) := by
  rw [alt, Fin.sum_univ_succ]
  simp [alt, pow_succ, sub_eq_add_neg, Finset.sum_neg_distrib]

private theorem alt_sub {n : ℕ} (f g : Fin n → A) :
    alt (fun j => f j - g j) = alt f - alt g := by
  simp [alt, smul_sub, Finset.sum_sub_distrib]

/-- Each pair of deleted vertices occurs twice with opposite signs. -/
private theorem alt_alt (n : ℕ) (f : Fin (n+1) → Fin n → A)
    (h : ∀ i j : Fin n, i ≤ j → f i.castSucc j = f j.succ i) :
    alt (fun i => alt (f i)) = 0 := by
  induction n with
  | zero => simp [alt]
  | succ n ih =>
    have h₀ (j : Fin (n+1)) : f 0 j = f j.succ 0 := h 0 j (Fin.zero_le j)
    have h₁ := ih (fun i j => f i.succ j.succ)
      (fun i j hij => h i.succ j.succ (Fin.succ_le_succ_iff.mpr hij))
    rw [alt_succ]
    change alt (f 0) - alt (fun i : Fin (n+1) => alt (f i.succ)) = 0
    have expand (j : Fin (n+1)) := alt_succ (f j.succ)
    simp_rw [expand]
    rw [alt_sub]
    change _ - (_ - alt (fun i : Fin (n+1) => alt (fun j : Fin n => f i.succ j.succ))) = 0
    rw [h₁, sub_zero, sub_eq_zero]
    exact congrArg alt (funext h₀)

theorem sum_sum_faces {n : ℕ} (f : Fin (n+1) → Fin n → A)
    (h : ∀ i j : Fin n, i ≤ j → f i.castSucc j = f j.succ i) :
    (∑ i, ((-1 : ℤ)^i.val) • ∑ j, ((-1 : ℤ)^j.val) • f i j) = 0 :=
  alt_alt n f h

theorem face_face {J : Type*} [Preorder J] {n : ℕ} (s : Fin (n+2) ↪o J)
    {i j : Fin (n+1)} (h : i ≤ j) :
    face (face s i.castSucc) j = face (face s j.succ) i := by
  ext k
  apply congrArg s
  apply Fin.ext
  change (i.castSucc.succAbove (j.succAbove k)).val = (j.succ.succAbove (i.succAbove k)).val
  simp only [Fin.succAbove]
  split_ifs <;> simp only [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.coe_castSucc] at * <;> omega

/-- The composite of two consecutive coboundaries is zero, also at degree zero. -/
theorem d_d {K : Type u} [LinearOrder K] {n : ℕ} (Φ : Family K A n) : d (d Φ) = 0 := by
  funext ξ s
  exact sum_sum_faces (n := n+1) (fun i j => Φ ξ (face (face s i) j))
    (fun _ _ h => congrArg (Φ ξ) (face_face s h))

end Coherence
