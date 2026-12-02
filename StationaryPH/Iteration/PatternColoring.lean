import StationaryPH.Iteration.ClosedMasterIteration
import StationaryPH.Forcing.MasterPattern
import StationaryPH.Levy.ProductExtension

namespace Threading.Material
open Set Cardinal FirstOrder Levy Forcing Forcing.SetFormula Extraction Extraction.InternalSets
universe u
noncomputable section
variable {κ : Cardinal.{u}}

/-- The graph of a countable coloring of pairs is in H(κ⁺). -/
theorem hereditarySize_countable_coloring (hu : ℵ₀ < κ)
    (c : PairColoring κ.ord.toType (ℵ₀ : Cardinal.{u}).ord.toType) :
    HasHereditarySizeLE κ (Coding.coloringGraphWith (vertex κ) (vertex ℵ₀) c) := by
  classical
  let I := {e : Sym2 κ.ord.toType // ¬e.IsDiag}
  letI : Infinite κ.ord.toType := Cardinal.infinite_iff.mpr (by simpa using hu.le)
  have small : #I ≤ κ := calc
    #I ≤ #(Finset κ.ord.toType) := mk_le_of_injective (Subtype.val_injective.comp (pairEquivFinset κ.ord.toType).injective)
    _ = κ := by rw [mk_finset_of_infinite,mk_ord_toType]
  let v := Ordinal.principalSegToType (ord_lt_ord.2 hu)
  have hκ := hereditarySize_subset_ord hu.le (univ : Set κ.ord.toType)
  have color (i : (ℵ₀ : Cardinal.{u}).ord.toType) : HasHereditarySizeLE κ (vertex ℵ₀ i) :=
    hκ.mem (mem_subsetCode.2 ⟨v i,trivial,ordinalValue_principal v i⟩)
  let F (p : I) := ZFSet.pair (finCode (vertex κ) (pairEquivFinset κ.ord.toType p).1) (vertex ℵ₀ (c p))
  exact hereditarySize_of_subset_range hu.le small (f := F) (fun i => HasHereditarySizeLE.pair hu.le
    (hereditarySize_subset_ord hu.le (pairEquivFinset κ.ord.toType i).1) (color _)) (fun _ h => h)

/-- Transfer of (1.1) along an equivalence of color sets. -/
theorem countable_pattern_nat
    (patterns : ∀ c : PairColoring κ.ord.toType (ℵ₀ : Cardinal.{u}).ord.toType,
      ∃ (B : Set κ.ord.toType) (i : (ℵ₀ : Cardinal.{u}).ord.toType), StationaryPattern c i B) (c : PairColoring κ.ord.toType) :
    ∃ (B : Set κ.ord.toType) (i : ℕ), StationaryPattern c i B := by
  let e : (ℵ₀ : Cardinal.{u}).ord.toType ≃ ℕ :=
    (Cardinal.eq.mp (show #(ℵ₀ : Cardinal.{u}).ord.toType = #(ULift.{u} ℕ) by simp)).some.trans Equiv.ulift
  obtain ⟨B,i,H⟩ := patterns (e.symm ∘ c)
  refine ⟨B,e i,?_⟩
  have neigh (x : κ.ord.toType) : neighbors (e.symm ∘ c) i x = neighbors c (e i) x := by
    ext y
    simp only [neighbors,Set.mem_setOf_eq,Function.comp_apply]
    exact exists_congr (fun h => e.symm_apply_eq)
  simpa only [StationaryPattern,gamma,neigh] using H

end
end Threading.Material
