import StationaryPH.Extraction

namespace Extraction
open Set Cardinal
universe u

/-- Theorem 4.1 with the coloring on the two-element subsets of κ. -/
theorem common_neighbor_extraction_finset {κ : Cardinal.{u}} (hκ : κ.IsRegular ∧ ℵ₀ < κ)
    {I : Ideal κ.ord.toType} (hI : I.Uniform κ) (hc : I.Complete κ) (hd : I.ClosedDense)
    (c : {s : Finset κ.ord.toType // s.card = 2} → ℕ) :
    ∃ (X : Set κ.ord.toType) (i : ℕ), #X = κ ∧
      ∀ F : Finset κ.ord.toType, ↑F ⊆ X →
        let Γ := {y ∈ X | ∀ x ∈ F, ∃ hxy : x ≠ y, c ⟨{x,y}, Finset.card_pair hxy⟩ = i}
        #Γ = κ ∧ (I.Normal → I.Pos Γ) := by
  let d : PairColoring κ.ord.toType := c ∘ pairEquivFinset _
  obtain ⟨i,X,H⟩ := common_neighbor_extraction hκ hI hc hd d
  have size := (H ∅ (by simp)).1
  refine ⟨X,i,by simpa only [gamma_empty] using size,?_⟩
  intro F hF
  have e : gamma d i X F =
      {y ∈ X | ∀ x ∈ F, ∃ hxy : x ≠ y, c ⟨{x,y}, Finset.card_pair hxy⟩ = i} := by
    ext y
    apply and_congr_right
    intro _
    apply forall_congr'
    intro x
    apply forall_congr'
    intro _
    change (∃ hxy : x ≠ y, d ⟨s(x,y),fun hd => hxy (Sym2.mk_isDiag_iff.mp hd)⟩ = i) ↔ _
    apply exists_congr
    intro hxy
    exact iff_of_eq (congrArg (· = i) (congrArg c (Subtype.ext (pairEquivFinset_mk x y hxy))))
  exact e ▸ H F hF

end Extraction
