import StationaryPH.Iteration.Equivalence
import StationaryPH.Forcing.QuotientNames

namespace Threading
open Set Cardinal Extraction Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {κ : Cardinal.{u}} {A J : Type u} [AddCommGroup A]
private abbrev K (κ : Cardinal.{u}) := κ.ord.toType

/-- Projection to the common first coordinate of the equal-height tuple. -/
def powerProjection (κ : Cardinal.{u}) (A J : Type u) [AddCommGroup A] :
    ForcingProjection (ThreadsAtHeight (K κ) A J) (Approx (K κ) A) where
  map x := x.val.1.condition
  mono _ _ h := h.1.condition
  lift x p hp := by
    obtain ⟨d,hd,e⟩ := x.val.1.projection_lift p hp
    have lift (i : J) := (x.val.2 i).projection_lift p (by rw [x.prop i]; exact hp)
    choose f hl he using lift
    exact ⟨⟨(d,f),fun i => (he i).trans e.symm⟩,⟨hd,hl⟩,e.le⟩

/-- An indexing set of nonzero ordinal length has a distinguished coordinate. -/
def ordinalPowerZero {η : Ordinal.{u}} (hη : η ≠ 0) : η.toType :=
  (Ordinal.principalSegToType (bot_lt_iff_ne_bot.2 hη : (0 : Ordinal.{u}) < η)).top

def ordinalPowerIndex {η : Ordinal.{u}} (hη : η ≠ 0) :
    Option {x : η.toType // x ≠ ordinalPowerZero hη} ≃ η.toType :=
  (Equiv.optionSubtypeNe _)

end
end Threading
