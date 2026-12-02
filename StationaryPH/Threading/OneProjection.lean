import StationaryPH.Threading.PowerQuotient

namespace Threading
open Set Cardinal Extraction
universe u v w
variable {K : Type u} [LinearOrder K] {A : Type v} [AddCommGroup A]

private theorem last_agrees (p : OneApprox K A) (a : Iic p.height) :
    rowClass (res a.prop (p.rows ⟨p.height,le_refl _⟩)) = rowClass (p.rows a) := by
  rcases lt_or_eq_of_le a.prop with h | h
  · exact (trivializes_zero_iff p.rows).1 p.thread a ⟨p.height,le_refl _⟩ h
  · obtain ⟨x,hx⟩ := a
    dsimp only at h
    subst x
    rfl

/-- A one-coherent condition together with a function trivializing its rows. -/
structure OneWithTrivializer (K : Type u) [LinearOrder K] (A : Type v) [AddCommGroup A] where
  condition : OneApprox K A
  trivializer : Row condition.height A
  agrees : ∀ a : Iic condition.height, rowClass (res a.prop trivializer) = rowClass (condition.rows a)

namespace OneWithTrivializer

structure Extends (p q : OneWithTrivializer K A) : Prop where
  condition : p.condition ≤ q.condition
  rows : ∀ x : Iio q.condition.height, p.trivializer ⟨x.val,x.prop.trans_le condition.height⟩ = q.trivializer x

instance : PartialOrder (OneWithTrivializer K A) where
  le := Extends
  le_refl _ := ⟨le_rfl,fun _ => rfl⟩
  le_trans p q r hp hq := ⟨hp.condition.trans hq.condition,fun x =>
    (hp.rows ⟨x.val,x.prop.trans_le hq.condition.height⟩).trans (hq.rows x)⟩
  le_antisymm p q hp hq := by
    obtain ⟨p,g,hg⟩ := p
    obtain ⟨q,f,hf⟩ := q
    obtain rfl : p = q := le_antisymm hp.condition hq.condition
    have e : g = f := funext hp.rows
    subst f
    rfl

theorem onto : Function.Surjective (condition : OneWithTrivializer K A → OneApprox K A) :=
  fun p => ⟨⟨p,p.rows ⟨p.height,le_refl _⟩,last_agrees p⟩,rfl⟩

theorem lift (p : OneWithTrivializer K A) (q : OneApprox K A) (hq : q ≤ p.condition) :
    ∃ r ≤ p, r.condition = q := by
  classical
  let a : Iic q.height := ⟨p.condition.height,hq.height⟩
  let g := q.rows ⟨q.height,le_refl _⟩
  have hag : rowClass p.trivializer = rowClass (res hq.height g) := by
    have he := p.agrees ⟨p.condition.height,le_refl _⟩
    change rowClass p.trivializer = rowClass (p.condition.rows ⟨p.condition.height,le_refl _⟩) at he
    exact he.trans ((congrArg rowClass (hq.rows ⟨_,le_refl _⟩)).symm.trans (last_agrees q a).symm)
  let f (x : Iio q.height) := if h : x.val < p.condition.height then p.trivializer ⟨x.val,h⟩ else g x
  let inc (x : Iio p.condition.height) : Iio q.height := ⟨x.val,x.prop.trans_le hq.height⟩
  have hfg : rowClass f = rowClass g := by
    apply (rowClass_eq_iff _ _).2
    apply (((rowClass_eq_iff _ _).1 hag).image inc).subset
    intro x hx
    change f x ≠ g x at hx
    by_cases h : x.val < p.condition.height
    · refine ⟨⟨x.val,h⟩,?_,rfl⟩
      change p.trivializer ⟨x.val,h⟩ ≠ g x
      simpa only [f,dif_pos h] using hx
    · exact (hx (dif_neg h)).elim
  refine ⟨⟨q,f,fun a => (res_congr a.prop hfg).trans (last_agrees q a)⟩,⟨hq,?_⟩,rfl⟩
  intro x
  exact dif_pos x.prop

/-- The union of a descending chain extends to any upper bound of its heights. -/
theorem lower_at {I : Type w} [LinearOrder I] (t : I → OneWithTrivializer K A) (ht : Antitone t)
    (η : K) (hη : ∀ i, (t i).condition.height ≤ η) :
    ∃ p : OneWithTrivializer K A, p.condition.height = η ∧ ∀ i, p ≤ t i := by
  classical
  let h (i : I) := (t i).condition.height
  let g (x : Iio η) := if e : ∃ i, x.val < h i then (t e.choose).trivializer ⟨x.val,e.choose_spec⟩ else 0
  have hg (i : I) (x : Iio η) (hx : x.val < h i) : g x = (t i).trivializer ⟨x.val,hx⟩ := by
    have e : ∃ i, x.val < h i := ⟨i,hx⟩
    rw [show g x = _ from dif_pos e]
    rcases le_total e.choose i with hh | hh
    · exact ((ht hh).rows ⟨x.val,e.choose_spec⟩).symm
    · exact (ht hh).rows ⟨x.val,hx⟩
  let f (a : Iic η) := if e : ∃ i, a.val ≤ h i then (t e.choose).condition.rows ⟨a.val,e.choose_spec⟩ else res a.prop g
  have hf (i : I) (a : Iic η) (ha : a.val ≤ h i) : f a = (t i).condition.rows ⟨a.val,ha⟩ := by
    have e : ∃ i, a.val ≤ h i := ⟨i,ha⟩
    rw [show f a = _ from dif_pos e]
    rcases le_total e.choose i with hh | hh
    · exact ((ht hh).condition.rows ⟨a.val,e.choose_spec⟩).symm
    · exact (ht hh).condition.rows ⟨a.val,ha⟩
  have agrees (a : Iic η) : rowClass (res a.prop g) = rowClass (f a) := by
    by_cases e : ∃ i, a.val ≤ h i
    · obtain ⟨i,hi⟩ := e
      rw [hf i a hi,← (t i).agrees ⟨a.val,hi⟩]
      exact congrArg rowClass (funext fun x => hg i ⟨x.val,x.prop.trans_le a.prop⟩ (x.prop.trans_le hi))
    · rw [show f a = _ from dif_neg e]
  have hc : OneCoherent f := fun a b hab =>
    (res_congr hab.le (agrees b).symm).trans (agrees a)
  exact ⟨⟨⟨η,f,(trivializes_zero_iff f).2 hc⟩,g,agrees⟩,rfl,fun i =>
    ⟨⟨hη i,fun a => hf i ⟨a.val,a.prop.trans (hη i)⟩ a.prop⟩,
      fun x => hg i ⟨x.val,x.prop.trans_le (hη i)⟩ x.prop⟩⟩

end OneWithTrivializer
end Threading
