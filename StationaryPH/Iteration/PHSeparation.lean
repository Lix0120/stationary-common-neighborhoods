import StationaryPH.Iteration.CoefficientPresentation
import StationaryPH.Coherence.CechVanishing

namespace Threading.Material
open Set Cardinal Extraction Forcing Forcing.SetFormula Levy Coherence
universe u v
noncomputable section
open private Threading.Material.aleph_two_regular from StationaryPH.Iteration.CechExtension

/-- The partition hypotheses of degrees one and two in the model of Theorem 1.3. -/
theorem theorem_1_3_partition {V : Set ZFSet.{u}} {κ : Cardinal.{u}} (v : ZFCMinus V) (pw : HasPowerSet V)
    (R : WeaklyCompactIn V κ) (hlt : ℵ_ 2 < κ) :
    ∃ c : ULift.{u} Coefficients ↪ ZFSet.{u}, ZFSet.range c ∈ V ∧ groupSub c ∈ V ∧
      InApproximationExtension v (ν := ℵ_ 2) Threading.Material.aleph_two_regular κ c
        (κ = ℵ_ 3 ∧ CountableStationaryPattern (ℵ_ 3 : Cardinal.{u}) ∧
          Partition.PH (ℵ_ 3 : Cardinal.{u}).ord.toType 1 ℕ ∧ ¬Partition.PH (ℵ_ 3 : Cardinal.{u}).ord.toType 2 ℕ ∧
          ∀ (B : Type v) [AddCommGroup B], Subsingleton (CoverCech.ordinalCohomology (ℵ_ 3 : Cardinal.{u}).ord B 1) ∧
            (Nontrivial B → Nontrivial (CoverCech.ordinalCohomology (ℵ_ 3 : Cardinal.{u}).ord B 2))) := by
  obtain ⟨c,hc,cs,h⟩ := theorem_1_3.{u,v} v pw R hlt
  refine ⟨c,hc,cs,?_⟩
  unfold InApproximationExtension
  intro D G gen V₁ w w' r gr ambient
  obtain ⟨k,pat,non⟩ := h G gen r gr ambient
  have hu : (ℵ₀ : Cardinal.{u}) < ℵ_ 3 := aleph0_lt_aleph_one.trans_le (aleph_le_aleph.2 (show (1 : Ordinal.{u}) ≤ 3 by norm_num))
  have reg : (ℵ_ 3 : Cardinal.{u}).IsRegular := by
    have s : Order.succ (2 : Ordinal.{u}) = 3 := by rw [Order.succ_eq_add_one]; norm_num
    exact s ▸ isRegular_aleph_succ 2
  have one := Partition.ph_one_of_stationary_pattern reg hu pat
  have no (ph : Partition.PH (ℵ_ 3 : Cardinal.{u}).ord.toType 2 ℕ) : False := by
    letI := non (ULift.{v} ℤ)
    letI := CoverCech.ordinal_subsingleton_of_ph (A := ULift.{v} ℤ) hu.le ph
    exact not_subsingleton (CoverCech.ordinalCohomology (ℵ_ 3 : Cardinal.{u}).ord (ULift.{v} ℤ) 2) inferInstance
  exact ⟨k,pat,one,no,fun B _ => ⟨CoverCech.ordinal_subsingleton_of_ph hu.le one,fun _ => non B⟩⟩

end
end Threading.Material
