import StationaryPH.Iteration.PatternColoring

namespace Threading.Material
open Set Cardinal FirstOrder Levy Forcing Forcing.SetFormula Extraction Extraction.InternalSets
universe u
noncomputable section
variable {κ : Cardinal.{u}}

/-- A countably closed forced embedding for the hereditary graph of a coloring gives (1.1). -/
theorem countable_pattern_of_embeddings (reg : κ.IsRegular) (hu : ℵ₀ < κ)
    (embeddings : ∀ x, HasHereditarySizeLE κ x → ∃ W : Set ZFSet.{u}, x ∈ W ∧ ClosedOmega W ∧
      (∃ i : W ↪ₑ[setLanguage] {t | HasHereditarySizeLE κ t}, ∀ a, (i a).1 = a.1) ∧
      ∃ (Q : Type u) (_ : Preorder Q) (_ : OrderTop Q), ClosedBelow (ℵ₁ : Cardinal.{u}) (univ : Set Q) ∧
        Nonempty (ForcedEmbedding W κ Q ⊤)) (c : PairColoring κ.ord.toType) :
    ∃ (B : Set κ.ord.toType) (i : ℕ), StationaryPattern c i B := by
  apply countable_pattern_nat _ c
  intro k
  obtain ⟨W,code,closed,⟨e,inc⟩,Q,o,top,cl,⟨j⟩⟩ := embeddings _ (hereditarySize_countable_coloring hu k)
  exact j.stationaryPattern_countable reg hu closed e inc (Descent.closedBelow_cone ⊤ cl) k code

end
end Threading.Material
