import StationaryPH.Threading.Cech
import StationaryPH.Threading.Names.AllCoefficients
import StationaryPH.Coherence.CechInjection

namespace Threading
open Set Cardinal Coherence Forcing Forcing.SetFormula Extraction.InternalSets
universe u v
noncomputable section
variable {κ : Cardinal.{u}} {A : Type v} [AddCommGroup A]

/-- A nontrivial two-coherent family gives a nonzero class in the full Čech cohomology of the ordinal. -/
theorem nontrivial_ordinalCech_two (hκ : ℵ₀ ≤ κ) (φ : Total κ.ord.toType A) (hφ : TwoCoherent φ)
    (h : ∀ ψ, ¬Trivializes φ ψ) : Nontrivial (CoverCech.ordinalCohomology κ.ord A 2) := by
  letI := Cardinal.noMaxOrder hκ
  exact CoverCech.ordinal_nontrivial_of_initial hκ (nontrivial_cech_two φ hφ h)

/-- The projections in Theorem 1.3 give nonzero degree-two Čech cohomology for every nonzero group. -/
theorem nontrivial_ordinalCech_all_coefficients (hκ : ℵ₀ ≤ κ) (φ : Total κ.ord.toType Coefficients)
    (hφ : TwoCoherent φ)
    (h : ∀ (i : CyclicIndex) (ψ : One (univ : Set κ.ord.toType) (CyclicGroup i)),
      ¬Trivializes (mapTwo (coefficientProjection i) φ) ψ)
    (B : Type v) [AddCommGroup B] [Nontrivial B] : Nontrivial (CoverCech.ordinalCohomology κ.ord B 2) := by
  letI := Cardinal.noMaxOrder hκ
  exact CoverCech.ordinal_nontrivial_of_initial hκ (nontrivial_cech_all_coefficients φ hφ h B)

variable [OrderBot κ.ord.toType] {M : Set ZFSet.{u}} {w : Approx κ.ord.toType (ULift.{u} Coefficients) → ZFSet.{u}}
    {G : Set (Approx κ.ord.toType (ULift.{u} Coefficients))}

/-- The degree-two Čech conclusion in the ambient generic extension of the threading forcing. -/
theorem generic_nontrivial_ordinalCech (hκ : κ.IsRegular) (hu : ℵ₁ < κ)
    (W : ZFCMinus M) (P : PosetIn M w) (hw : Function.Injective w) (gen : GenericOver M w G)
    (height : heightSets w ∈ M) (j : Position κ.ord.toType ↪ ZFSet.{u})
    (C : ∀ i, GroupIn M (ULift.{u} (CyclicGroup i)))
    (coords : ∀ i, (positionCode j (C i).code).coordinates ∈ M)
    (rows : ∀ i, (positionCode j (C i).code).rows ∈ M)
    (inc : ∀ i, tagRelation w (positionCode j (C i).code).two (approximationTags (liftedProjection i)) ∈ M)
    (ambient : extension M w G = Set.univ) (B : Type u) [AddCommGroup B] [Nontrivial B] :
    Nontrivial (CoverCech.ordinalCohomology κ.ord B 2) := by
  have allSets (x : ZFSet.{u}) : x ∈ extension M w G := ambient.symm ▸ Set.mem_univ x
  obtain ⟨e⟩ : Nonempty ((#B).ord.toType ≃ B) := Cardinal.eq.mp (mk_ord_toType _)
  let b : GroupIn (extension M w G) B := ⟨⟨ordinalValue ∘ e.symm,ordinalValue_injective.comp e.symm.injective⟩,
    allSets _,allSets _⟩
  obtain ⟨φ,hφ,_,h⟩ := generic_nontrivial_all_coefficients_univ hκ hu W P hw gen height j C coords rows inc B b
  exact nontrivial_ordinalCech_two (aleph0_lt_aleph_one.trans hu).le φ hφ (fun ψ => h ψ (allSets _))

end
end Threading
