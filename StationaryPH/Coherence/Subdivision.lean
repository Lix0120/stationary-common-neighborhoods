import StationaryPH.Coherence.Carrier
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Coherence
namespace Chains

open Set FreeAbelianGroup
universe u v w
variable {K : Type u} [LinearOrder K] {A : Type v} [AddCommGroup A] {n : ℕ}

/-- The correction `Φ + (d Φ) ∘ T` in Theorem 6.6. -/
noncomputable def corrected (F : ∀ {m}, Raw K (m+1) → K) (Φ : Family K A n) : Family K A n :=
  fun ξ s => Φ ξ s + evaluate (d Φ) ξ (homotopy F n (of (fun j => (s j).val)))

theorem modFinite_corrected (F : ∀ {m}, Raw K (m+1) → K) (Φ : Family K A n) (hΦ : ModFinite (d Φ) 0) :
    ModFinite Φ (corrected F Φ) := by
  intro s
  let u := homotopy F n (of ((s : Fin n → K)))
  apply ((evaluate_finite (d Φ) hΦ u).preimage Subtype.val_injective.injOn).subset
  intro ξ hξ he
  apply hξ
  change Φ ξ.val (above s ξ) = Φ ξ.val (above s ξ) + evaluate (d Φ) ξ.val u
  rw [he,add_zero]

theorem d_corrected {F : ∀ {m}, Raw K (m+1) → K} (Φ : Family K A (n+1))
    (hF : ∀ {m} (s : Raw K (m+1)), m+1 ≤ n+2 → ∀ j, s j ≤ F s)
    (hface : ∀ {m} (s : Raw K (m+2)), m+2 ≤ n+2 → ∀ j, F (erase s j) ≤ F s)
    (ξ : K) (s : Fin (n+2) ↪o Ioi ξ) :
    d (corrected F Φ) ξ s = evaluate (d Φ) ξ (subdivision F (n+2) (of (fun j => (s j).val))) := by
  let t : Raw K (n+2) := fun j => (s j).val
  have hT := homotopy_mem hF hface (n+1) t le_rfl (fun _ _ h => s.monotone h) ξ (fun j => (s j).2)
  have h₀ := evaluate_boundary_zero (d Φ) (d_d Φ) hT
  have he := congrArg (evaluate (d Φ) ξ) (boundary_homotopy F (n+1) (of t))
  simp only [map_add, h₀, zero_add, map_sub, evaluate_of] at he
  change _ = _ - value (d Φ) ξ (fun j => (s j).val) at he
  rw [value_embedding] at he
  calc
    d (corrected F Φ) ξ s = d Φ ξ s + evaluate (d Φ) ξ (homotopy F (n+1) (boundary (n+1) (of t))) := by
      simp only [d, corrected, boundary_of, map_sum, map_zsmul, smul_add, Finset.sum_add_distrib]
      rfl
    _ = _ := by rw [he]; abel

/-- The support of a sum of `m` rows, each of support at most `k`, has size at most `m * k`. -/
theorem support_sum_le {ι : Type w} [Fintype ι] (Θ : Family K A n) (hΘ : ModFinite Θ 0)
    (t : ι → Raw K n) (a : ι → ℤ) {k : ℕ} (hk : ∀ i, (rawSupport Θ (t i)).ncard ≤ k) :
    {ξ : K | evaluate Θ ξ (∑ i, a i • of (t i)) ≠ 0}.encard ≤ (Fintype.card ι * k : ℕ) := by
  classical
  let E (i : ι) := (rawSupport_finite Θ hΘ (t i)).toFinset
  let U := Finset.univ.biUnion E
  have hU : U.card ≤ Fintype.card ι * k := by
    apply Finset.card_biUnion_le_card_mul
    intro i _
    simpa only [E, ← Set.ncard_eq_toFinset_card _ (rawSupport_finite Θ hΘ (t i))] using hk i
  have hsub : {ξ : K | evaluate Θ ξ (∑ i, a i • of (t i)) ≠ 0} ⊆ (↑U : Set K) := by
    intro ξ he
    by_contra hout
    apply he
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    have hξ : value Θ ξ (t i) = 0 := by
      by_contra h
      apply hout
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (Set.Finite.mem_toFinset _).mpr h⟩
    rw [map_zsmul,evaluate_of,hξ,smul_zero]
  exact (encard_le_encard hsub).trans (by simpa only [encard_coe_eq_coe_finsetCard] using (show (U.card : ℕ∞) ≤ ↑(Fintype.card ι * k) by exact_mod_cast hU))

end Chains
end Coherence
