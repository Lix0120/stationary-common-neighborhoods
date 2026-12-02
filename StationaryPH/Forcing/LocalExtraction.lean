import StationaryPH.Forcing.FiniteCodes
import StationaryPH.LocalModel

namespace Forcing
open Set Cardinal Extraction Extraction.InternalSets SetFormula
universe u
noncomputable section

/-- Lemma 5.5. The code for the finite subsets of κ is in the countably closed model. -/
theorem local_extraction {κ : Cardinal.{u}} {W : Set ZFSet.{u}} (hreg : κ.IsRegular) (hu : ℵ₀ < κ)
    (modW : ZFCMinus W) (hκ : kappaSet κ ∈ W) (hω : ClosedOmega W)
    (I : Order.Ideal (subsets modW.separationReplacement hκ)) [I.IsProper]
    (hI : LocalIdealProperties (vertex κ) W I) (hd : ∃ d, DenseInAlgebra I d)
    (c : PairColoring κ.ord.toType) (hc : Coding.coloringGraph (vertex κ) c ∈ W) :
    ∃ (i : ℕ) (X : subsets modW.separationReplacement hκ), X ∉ I ∧
      ∀ F : Finset κ.ord.toType, ↑F ⊆ X.1 →
        ∃ Y : subsets modW.separationReplacement hκ, Y.1 = gamma c i X.1 F ∧ Y ∉ I := by
  have hD : ZFSet.range (vertex κ) ∈ W := by rw [range_eq_subsetCode]; exact hκ
  exact extraction_for_internal_sets hreg hu modW.separationReplacement hκ hω
    (FiniteCodes.coding modW hω hu.le hD) I hI hd c hc

end
end Forcing
