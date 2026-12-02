import StationaryPH.Extraction.Normal
import StationaryPH.Extraction.General

namespace Extraction

open Set Cardinal
universe u

/-- Theorem 4.1. In the normal case the same witnesses give positive common neighborhoods. -/
theorem common_neighbor_extraction {κ : Cardinal.{u}} (hκ : κ.IsRegular ∧ ℵ₀ < κ)
    {I : Ideal κ.ord.toType} (hI : I.Uniform κ) (hc : I.Complete κ)
    (hd : I.ClosedDense) (c : PairColoring κ.ord.toType) :
    ∃ (i : ℕ) (X : Set κ.ord.toType), ∀ F : Finset κ.ord.toType, ↑F ⊆ X →
      #(gamma c i X F) = κ ∧ (I.Normal → I.Pos (gamma c i X F)) := by
  obtain ⟨i, B, hB⟩ := exists_frequentSeq (countablyComplete_of_complete hκ.2 hc)
    (singleton_null_of_uniform hκ.2 hI) hd c
  refine ⟨i, ?_⟩
  by_cases hn : I.Normal
  · obtain ⟨X, _, _, hX⟩ := normal_extraction hκ.2 hI hc hn hB
    refine ⟨X, fun F hF => ⟨?_, fun _ => hX F hF⟩⟩
    apply le_antisymm ((mk_set_le _).trans_eq (mk_ord_toType κ))
    exact le_of_not_gt (fun hsmall => hX F hF (hI _ hsmall))
  · obtain ⟨X, _, hX⟩ := extract_of_frequentSeq hκ.2 hI hc hB
    exact ⟨X, fun F hF => ⟨hX F hF, fun h => (hn h).elim⟩⟩

end Extraction
