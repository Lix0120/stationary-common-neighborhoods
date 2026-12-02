import StationaryPH.Coherence.Flags
import StationaryPH.Coherence.Subdivision

/-!
# Theorem 6.6

`Chains.boundary_cone` gives (6.4). `Chains.boundary_subdivision` and
`Chains.boundary_homotopy` give (6.5). `Chains.subdivision_flags` gives the expansion
of `S[s]` into `(n+1)!` signed full-flag images for an `n`-family. The group of formal
sums is free on all tuples. In a nondecreasing tuple, a repeated vertex has value zero,
and its two equal faces have opposite signs (`Chains.evaluate_boundary`).

`trivial_of_ph` is the coherent-family assertion of Theorem 6.6. The identification
with Čech cohomology is a separate comparison theorem.
-/

namespace Coherence

open Set FreeAbelianGroup Chains
universe u v
variable {K : Type u} [LinearOrder K] {A : Type v} [AddCommGroup A] {n : ℕ}

/-- The common full-flag color bounds the support of the corrected coboundary. -/
theorem bounded_correction_of_ph (hPH : Partition.PH K (n+1) ℕ) (Φ : Family K A (n+1))
    (hΦ : ModFinite (d Φ) 0) :
    ∃ (k : ℕ) (Ψ : Family K A (n+1)), ModFinite Φ Ψ ∧ BoundedErrors ((n+2).factorial * k) (d Ψ) 0 := by
  classical
  let c (s : Raw K (n+2)) := (rawSupport (d Φ) s).ncard
  obtain ⟨F, hF, k, hk⟩ := hPH c
  refine ⟨k, corrected (extendTuple F) Φ, modFinite_corrected _ _ hΦ, ?_⟩
  intro s
  let t (p : FlagIndex (n+2)) (j : Fin (n+2)) := F ((flag (s : Raw K (n+2)) p).face j)
  let u := ∑ p : FlagIndex (n+2), flagSign p • of (t p)
  have hu : {ξ : K | evaluate (d Φ) ξ u ≠ 0}.encard ≤ ((n+2).factorial * k : ℕ) := by
    rw [← card_flagIndex]
    exact support_sum_le (d Φ) hΦ t flagSign (fun p => (hk (flag _ p)).le)
  apply le_trans _ hu
  apply encard_le_encard_of_injOn (f := Subtype.val) _ Subtype.val_injective.injOn
  intro ξ hξ he
  apply hξ
  change d (corrected (extendTuple F) Φ) ξ.val (above s ξ) = 0
  rw [d_corrected Φ (le_extendTuple hF) (extendTuple_erase_le hF) ξ.val (above s ξ)]
  change evaluate (d Φ) ξ.val (subdivision (extendTuple F) (n+2) (of (s : Raw K (n+2)))) = 0
  rw [subdivision_flags]
  exact he

/-- Theorem 6.6, the coherent-family statement for every positive degree and every abelian group. -/
theorem trivial_of_ph [Nonempty K] [NoMaxOrder K] (hPH : Partition.PH K (n+1) ℕ)
    (Φ : Family K A (n+1)) (hΦ : ModFinite (d Φ) 0) : ∃ Ω : Family K A n, ModFinite Φ (d Ω) := by
  obtain ⟨_, Ψ, hΨ, hbound⟩ := bounded_correction_of_ph hPH Φ hΦ
  obtain ⟨Ω,hΩ⟩ := trivial_of_bounded_errors Ψ hbound
  exact ⟨Ω,hΨ.trans hΩ⟩

end Coherence
