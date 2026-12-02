import StationaryPH.UltrapowerElementarity
import StationaryPH.Forcing.ModelOperations
import StationaryPH.Forcing.SeedUltrapower

namespace Forcing.SetFormula
open Set Cardinal FirstOrder Extraction.InternalSets
universe u
noncomputable section

variable {κ : Cardinal.{u}} {M : Set ZFSet.{u}} (M₀ : ZFCMinus M)
    (hK : kappaSet κ ∈ M) (U : NormalMUltrafilter M (vertex κ))

include hK in
private theorem ordinalRange : ZFSet.range (vertex κ) ∈ M := (range_eq_subsetCode _).symm ▸ hK

/-- The transitive collapse of the well-founded ultrapower of a weak κ-model. -/
def normalUltrapower [Small.{u} M] (hwf : WellFounded U.rel) : TransitiveUltrapower U :=
  U.toTransitive M₀.separationReplacement (ordinalRange hK) ordinalValue_injective
    (NormalMUltrafilter.hasWitness_of_choice M₀.separationReplacement (ordinalRange hK)
      ordinalValue_injective M₀.choiceFunctions) hwf

variable [Small.{u} M] (hwf : WellFounded U.rel)

/-- The elementary embedding of the normal M-ultrapower. -/
def normalEmbedding : M ↪ₑ[setLanguage] target (normalUltrapower M₀ hK U hwf) :=
  elementaryEmbedding (normalUltrapower M₀ hK U hwf) M₀ M₀.separationReplacement (ordinalRange hK) ordinalValue_injective

theorem normalEmbedding_fixed (a : κ.ord.toType) (ha : vertex κ a ∈ M) :
    (normalEmbedding M₀ hK U hwf ⟨_,ha⟩).1 = vertex κ a :=
  (normalUltrapower M₀ hK U hwf).fixed M₀.separationReplacement (ordinalRange hK) a

theorem normalEmbedding_moved :
    kappaSet κ ∈ (normalEmbedding M₀ hK U hwf ⟨_,hK⟩).1 := by
  let N := normalUltrapower M₀ hK U hwf
  have h : N.val (TransitiveUltrapower.identity M₀.separationReplacement (ordinalRange hK)) ∈
      N.j M₀.separationReplacement (ordinalRange hK) _ hK :=
    (N.mem_iff _ _).2 (.of_forall fun (x : κ.ord.toType) => mem_subsetCode.2 ⟨x,trivial,rfl⟩)
  exact (congrArg (fun z => z ∈ N.j M₀.separationReplacement (ordinalRange hK) _ hK)
    (N.identity_eq M₀.separationReplacement (ordinalRange hK))).mp h

/-- The (3.2) representation for the actual ultrapower embedding. -/
theorem normalEmbedding_represent (a : target (normalUltrapower M₀ hK U hwf)) :
    ∃ f : InternalFunction M (vertex κ),
      valueAt (normalEmbedding M₀ hK U hwf ⟨graph (vertex κ) f.1,f.2⟩).1 (kappaSet κ) = a.1 :=
  (normalUltrapower M₀ hK U hwf).represent M₀.separationReplacement (ordinalRange hK) a.2

end
end Forcing.SetFormula
