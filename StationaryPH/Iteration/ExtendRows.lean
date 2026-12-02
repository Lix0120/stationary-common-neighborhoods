import StationaryPH.Threading.Projection

namespace Threading.Paired
open Set
universe u v
variable {K : Type u} [LinearOrder K] {A : Type v} [AddCommGroup A]
variable (p : Paired K A) (s : Approx K A) (hs : s ≤ p.condition)

/-- The correction in the last row of the old paired condition, extended by zero. -/
def correction (x : K) : A := if h : x < p.condition.height then
  p.rows ⟨_,le_rfl⟩ ⟨x,h⟩ - topThread s.rows ⟨_,hs.height⟩ ⟨x,h⟩ else 0

def extendRows (a : Iic s.height) : Row a.1 A := if h : a.1 ≤ p.condition.height then
  p.rows ⟨a.1,h⟩ else fun x => correction p s hs x.1 + topThread s.rows a x

theorem extendRows_old (a : Iic p.condition.height) :
    extendRows p s hs ⟨a.1,a.2.trans hs.height⟩ = p.rows a := dif_pos a.2

theorem extendRows_trivializes : Trivializes s.rows (extendRows p s hs) := by
  let χ := topThread s.rows
  let f (a : Iic s.height) : Row a.1 A := fun x => correction p s hs x.1
  have co (a b : Iic s.height) (h : a.1 ≤ b.1) : res h (f b) = f a := rfl
  have shift : Trivializes s.rows (fun a => f a + χ a) := by
    intro a b hab
    rw [res_add,co,rowClass_add,rowClass_add,topThread_trivializes s.rows s.coherent a b hab]
    change _ - _ = _ + _ - (_ + _)
    abel
  apply shift.congr_rows
  intro a
  by_cases ha : a.1 ≤ p.condition.height
  · rw [show extendRows p s hs a = p.rows ⟨a.1,ha⟩ from dif_pos ha]
    let h : Iic s.height := ⟨p.condition.height,hs.height⟩
    have fp : f a = res ha (p.rows ⟨_,le_rfl⟩) - res ha (χ h) := by
      funext x
      exact dif_pos (x.2.trans_le ha)
    rw [fp,rowClass_add,sub_eq_add_neg,rowClass_add,rowClass_neg]
    rcases lt_or_eq_of_le ha with hlt|he
    · have hold := p.thread ⟨a.1,ha⟩ ⟨p.condition.height,le_rfl⟩ hlt
      have hnew := topThread_trivializes s.rows s.coherent a h hlt
      rw [hs.rows ⟨a.1,ha⟩ ⟨_,le_rfl⟩ hlt] at hnew
      change rowClass _ = rowClass (res _ (χ h)) - rowClass (χ a) at hnew
      rw [hold] at hnew
      calc
        _ = rowClass (res ha (p.rows ⟨_,le_rfl⟩)) -
            (rowClass (res ha (p.rows ⟨_,le_rfl⟩)) - rowClass (p.rows ⟨a.1,ha⟩)) := by abel
        _ = _ := by rw [hnew]; abel
    · obtain rfl : a = h := Subtype.ext he
      change rowClass _ = rowClass (p.rows ⟨_,le_rfl⟩) + -rowClass (χ h) + rowClass (χ h)
      abel
  ·
    exact congrArg rowClass (dif_neg ha)

end Threading.Paired
