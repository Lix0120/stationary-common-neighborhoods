import StationaryPH.Square.Limits
import StationaryPH.Square.Obstruction
import StationaryPH.Levy.FiniteProductExtension

namespace Square
open Cardinal Partition
universe u

/-- For regular uncountable κ, PH₁(κ) excludes a coherent sequence of clubs without a thread. -/
theorem not_onLimits_of_ph_one {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hu : ℵ₀ < κ) (h : PH κ.ord.toType 1 ℕ) :
    ¬ OnLimits κ := fun sq => not_ph_one hκ hu ((principle_iff_onLimits κ).2 sq) h

/-- The two instances of ¬□ in the lower bound of Corollary 8.5. -/
theorem corollary_8_5_no_square (ph : PH ((ℵ_ 2 : Cardinal.{u}).ord.toType × (ℵ_ 5 : Cardinal.{u}).ord.toType) 1 ℕ) :
    ¬ OnLimits (ℵ_ 2 : Cardinal.{u}) ∧ ¬ OnLimits (ℵ_ 5 : Cardinal.{u}) := by
  obtain ⟨ha,hb⟩ := corollary_8_5_coordinates ph
  have reg (a : ℕ) : (ℵ_ (a : Ordinal.{u})).IsRegular := Levy.aleph_nat_regular a
  have uncount (a : ℕ) (h : 0 < a) : ℵ₀ < ℵ_ (a : Ordinal.{u}) := by
    rw [← aleph_zero]; exact aleph_lt_aleph.2 (by exact_mod_cast h)
  have r₂ : (ℵ_ 2 : Cardinal.{u}).IsRegular := by simpa using reg 2
  have r₅ : (ℵ_ 5 : Cardinal.{u}).IsRegular := by simpa using reg 5
  exact ⟨not_onLimits_of_ph_one r₂ (by simpa using uncount 2 (by decide)) ha,
    not_onLimits_of_ph_one r₅ (by simpa using uncount 5 (by decide)) hb⟩

end Square
