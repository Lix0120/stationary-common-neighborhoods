import StationaryPH.Threading.Coefficients

namespace Threading

open Set Filter
universe u v w
variable {K : Type u} [LinearOrder K] {D : Set K} {A : Type v} [AddCommGroup A] {B : Type w} [AddCommGroup B]

def mapOne (π : A → B) (ψ : One D A) : One D B := fun a x => π (ψ a x)

/-- A section of π permits correcting a trivializer in the projected coordinate. -/
def correct (π : A →+ B) (s : B →+ A) (w : One D A) (ψ v : One D B) : One D A :=
  fun a x => w a x + s (ψ a x - v a x - π (w a x))

theorem correct_thread (π : A →+ B) (s : B →+ A) (φ : Two D A) (w : One D A) (ψ v : One D B)
    (hw : Trivializes φ w) (hψ : Trivializes (mapTwo π φ) ψ) (hv : OneCoherent v) :
    Trivializes φ (correct π s w ψ v) := by
  intro a b hab
  have h1 : ∀ᶠ x in cofinite, φ a b hab x = res hab.le (w b) x - w a x := Germ.coe_eq.mp (hw a b hab)
  have h2 : ∀ᶠ x in cofinite, π (φ a b hab x) = res hab.le (ψ b) x - ψ a x := Germ.coe_eq.mp (hψ a b hab)
  have h3 : ∀ᶠ x in cofinite, res hab.le (v b) x = v a x := Germ.coe_eq.mp (hv a b hab)
  apply Germ.coe_eq.mpr
  filter_upwards [h1,h2,h3] with x h1 h2 h3
  have he : res hab.le (ψ b) x - res hab.le (v b) x - π (res hab.le (w b) x) = ψ a x - v a x - π (w a x) := by
    apply sub_eq_zero.mp
    calc
      _ = (res hab.le (ψ b) x - ψ a x) - (π (res hab.le (w b) x) - π (w a x)) := by rw [h3]; abel
      _ = 0 := by rw [← h2,h1,map_sub,sub_self]
  change φ a b hab x = (res hab.le (w b) x + s _) - (w a x + s _)
  change ψ b ⟨x.val,x.prop.trans_le hab.le⟩ - v b ⟨x.val,x.prop.trans_le hab.le⟩ - π (w b ⟨x.val,x.prop.trans_le hab.le⟩) = _ at he
  rw [h1,he]
  abel

theorem project_correct (π : A →+ B) (s : B →+ A) (hs : Function.RightInverse s π)
    (w : One D A) (ψ v : One D B) (a : D) (x : Iio a.val) :
    π (correct π s w ψ v a x) = ψ a x - v a x := by
  rw [correct,map_add,hs _]
  abel

end Threading
