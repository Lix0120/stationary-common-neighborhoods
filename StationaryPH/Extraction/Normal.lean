import StationaryPH.Stationary
import StationaryPH.Extraction.Frequent
import StationaryPH.Extraction.Good
import Mathlib.Data.Finset.Max

namespace Extraction

open Set Cardinal

universe u v
variable {κ : Cardinal.{u}}

/-- Theorem 4.4. The complement of `X` in the union of the frequent sequence is null. -/
theorem normal_extraction {I : Ideal κ.ord.toType} (hu : ℵ₀ < κ)
    (hI : I.Uniform κ) (hc : I.Complete κ) (hn : I.Normal)
    {C : Type v} {c : PairColoring κ.ord.toType C} {i : C} {B : ℕ → Set κ.ord.toType}
    (hB : FrequentSeq I c i B) :
    ∃ X ⊆ ⋃ n, B n, I.Null ((⋃ n, B n) \ X) ∧
      ∀ F : Finset κ.ord.toType, ↑F ⊆ X → I.Pos (gamma c i X F) := by
  classical
  haveI : Infinite κ.ord.toType := Cardinal.infinite_iff.mpr (by simpa using hu.le)
  obtain ⟨q⟩ : Nonempty (Finset κ.ord.toType ≃ κ.ord.toType) :=
    Cardinal.eq.mp (Cardinal.mk_finset_of_infinite _)
  let C := finiteClosurePoints (κ := κ) q
  have hC : IsClub C := isClub_finiteClosurePoints (Ideal.isRegular hu hI hc) hu q
  have hnullC : I.Null Cᶜ := I.null_of_nonstationary hu hI hn _ (fun h => by
    obtain ⟨x,hx,hxC⟩ := h C hC
    exact hx hxC)
  let E := exceptional I c i B
  let Z : Set κ.ord.toType := {β | ∃ ξ < β, β ∈ E (q.symm ξ)}
  let X := ((⋃ n, B n) ∩ C) \ Z
  have hZ : I.Null Z :=
    hn _ (fun ξ => exceptional_null (countablyComplete_of_complete hu hc) hB (q.symm ξ))
  have hBX : I.Null ((⋃ n, B n) \ X) := by
    apply I.subset _ (I.union hnullC hZ)
    intro β h
    by_cases hC : β ∈ C
    · right
      by_contra hnZ
      exact h.2 ⟨⟨h.1, hC⟩, hnZ⟩
    · exact Or.inl hC
  have hg (F : Finset κ.ord.toType) : ↑F ⊆ X → Good I c i B F := by
    induction F using Finset.induction_on_max with
    | h0 => exact fun _ => good_empty hB
    | step β F hlt ih =>
      intro h
      have hβ : β ∈ X := h (Finset.mem_insert_self _ _)
      have hF := ih (fun _ hx => h (Finset.mem_insert_of_mem hx))
      have hq : q F < β := hβ.1.2 F hlt
      by_contra hbad
      apply hβ.2
      refine ⟨q F, hq, ?_⟩
      rw [q.symm_apply_apply]
      refine ⟨hβ.1.1, hF, ?_⟩
      convert hbad using 1
      congr! 3
  refine ⟨X, fun _ h => h.1.1, hBX, ?_⟩
  intro F hF hnull
  obtain ⟨m, hm⟩ := hg F hF
  apply hm m le_rfl
  apply I.subset _ (I.union hnull hBX)
  intro y hy
  by_cases hx : y ∈ X
  · exact Or.inl ⟨hx, hy.2⟩
  · exact Or.inr ⟨mem_iUnion.mpr ⟨m, hy.1⟩, hx⟩

/-- The normal ideal case of Theorem 4.1. -/
theorem common_neighbors_normal {I : Ideal κ.ord.toType} (hu : ℵ₀ < κ)
    (hI : I.Uniform κ) (hc : I.Complete κ) (hn : I.Normal) (hd : I.ClosedDense)
    (c : PairColoring κ.ord.toType) :
    ∃ (i : ℕ) (X : Set κ.ord.toType), ∀ F : Finset κ.ord.toType,
      ↑F ⊆ X → I.Pos (gamma c i X F) := by
  obtain ⟨i, B, hB⟩ := exists_frequentSeq (countablyComplete_of_complete hu hc)
    (singleton_null_of_uniform hu hI) hd c
  obtain ⟨X, _, _, hX⟩ := normal_extraction hu hI hc hn hB
  exact ⟨i, X, hX⟩

end Extraction
