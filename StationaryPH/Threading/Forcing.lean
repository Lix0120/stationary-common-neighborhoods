import StationaryPH.Threading.Gluing
import StationaryPH.Stationary

namespace Threading

open Set Cardinal
universe u v
variable {K : Type u} [LinearOrder K] {A : Type v} [AddCommGroup A]

abbrev Total (K : Type u) [LinearOrder K] (A : Type v) := Two (univ : Set K) A

private abbrev vertex (a : K) : (univ : Set K) := ⟨a,trivial⟩

/-- A condition of `T(Φ)` is a trivializer through its height. -/
structure Thread (Φ : Total K A) where
  height : K
  rows : One (Iic height) A
  thread : Trivializes (restrictTwo (subset_univ _) Φ) rows

variable {Φ : Total K A}

structure Extends (p q : Thread Φ) : Prop where
  height : q.height ≤ p.height
  rows : ∀ a : Iic q.height, p.rows ⟨a.val,a.prop.trans height⟩ = q.rows a

instance : PartialOrder (Thread Φ) where
  le := Extends
  le_refl p := ⟨le_rfl,fun _ => rfl⟩
  le_trans p q r hp hq := by
    obtain ⟨h₁,hr₁⟩ := hp
    obtain ⟨h₂,hr₂⟩ := hq
    exact ⟨h₂.trans h₁,fun a => (hr₁ ⟨a.val,a.prop.trans h₂⟩).trans (hr₂ a)⟩
  le_antisymm p q hp hq := by
    obtain ⟨h₁,hr₁⟩ := hp
    have e := le_antisymm hq.1 h₁
    cases p with | mk x f hf =>
      cases q with | mk y g hg =>
        change x = y at e
        subst y
        have he : f = g := funext hr₁
        subst g
        rfl

/-- The trivializing equations persist under a finite change in each row. -/
theorem Trivializes.congr_rows {D : Set K} {φ : Two D A} {ψ ψ' : One D A}
    (ht : Trivializes φ ψ) (h : ∀ a, rowClass (ψ' a) = rowClass (ψ a)) : Trivializes φ ψ' := by
  intro a b hab
  rw [res_congr hab.le (h b),h a]
  exact ht a b hab

private theorem shiftThread (η : K) (hΦ : TwoCoherent Φ) (g : Row η A) :
    Trivializes (restrictTwo (D := Iic η) (subset_univ _) Φ)
      (fun a => res a.prop g + topThread (restrictTwo (D := Iic η) (subset_univ _) Φ) a) := by
  let φ := restrictTwo (D := Iic η) (subset_univ _) Φ
  have hφ : TwoCoherent φ := fun a b c hab hbc => hΦ (vertex a.val) (vertex b.val) (vertex c.val) hab hbc
  intro a b hab
  simp only [res_add,rowClass_add,res_res]
  rw [topThread_trivializes φ hφ a b hab]
  abel

private def endRow (t : Thread Φ) (η : K) (hη : t.height < η) : Row t.height A :=
  t.rows ⟨t.height,le_rfl⟩ + Φ (vertex t.height) (vertex η) hη

private theorem endRow_agrees (hΦ : TwoCoherent Φ) (t : Thread Φ) (η : K) (hη : t.height < η)
    (a : Iic t.height) :
    rowClass (t.rows a + Φ (vertex a.val) (vertex η) (a.prop.trans_lt hη)) =
      rowClass (res a.prop (endRow t η hη)) := by
  rcases lt_or_eq_of_le a.prop with h | he
  · have eqn := hΦ (vertex a.val) (vertex t.height) (vertex η) h hη
    have ht := t.thread a ⟨t.height,le_rfl⟩ h
    change rowClass (Φ (vertex a.val) (vertex t.height) h) = _ at ht
    simp only [endRow,res_add,rowClass_add,eqn,ht]
    abel
  · obtain ⟨a,ha⟩ := a
    dsimp only at he
    subst a
    rfl

/-- Every descending countable chain in `T(Φ)` extends to any prescribed strict upper
bound of its heights. -/
theorem Thread.lower_at (hΦ : TwoCoherent Φ) (t : ℕ → Thread Φ) (ht : Antitone t)
    (η : K) (hη : ∀ n, (t n).height < η) : ∃ p : Thread Φ, p.height = η ∧ ∀ n, p ≤ t n := by
  classical
  let a n := (t n).height
  have ha : Monotone a := fun _ _ h => (ht h).1
  let f n := endRow (t n) η (hη n)
  have hf (m n) (h : m ≤ n) : rowClass (f m) = rowClass (res (ha h) (f n)) := by
    obtain ⟨hmn,hrows⟩ := ht h
    have e := hrows ⟨a m,le_rfl⟩
    have he := endRow_agrees hΦ (t n) η (hη n) ⟨a m,hmn⟩
    rw [e] at he
    exact he
  obtain ⟨g,hg⟩ := countable_rows a ha η (fun n => (hη n).le) f hf
  let φ := restrictTwo (D := Iic η) (subset_univ _) Φ
  let can (x : Iic η) := res x.prop g + topThread φ x
  let Ψ (x : Iic η) := if h : ∃ n, x.val ≤ a n then (t h.choose).rows ⟨x.val,h.choose_spec⟩ else can x
  have hΨ (n) (x : Iic η) (hx : x.val ≤ a n) : Ψ x = (t n).rows ⟨x.val,hx⟩ := by
    have h : ∃ n, x.val ≤ a n := ⟨n,hx⟩
    rw [show Ψ x = _ from dif_pos h]
    rcases le_total h.choose n with h₁ | h₁
    · exact ((ht h₁).2 ⟨x.val,h.choose_spec⟩).symm
    · exact (ht h₁).2 ⟨x.val,hx⟩
  have he (x : Iic η) : rowClass (Ψ x) = rowClass (can x) := by
    by_cases hh : ∃ n, x.val ≤ a n
    · obtain ⟨n,hn⟩ := hh
      rw [hΨ n x hn]
      have htop : x.val < η := hn.trans_lt (hη n)
      have hx := endRow_agrees hΦ (t n) η (hη n) ⟨x.val,hn⟩
      have hres := res_congr hn (hg n)
      change rowClass (res x.prop g) = rowClass (res hn (endRow (t n) η (hη n))) at hres
      simp only [rowClass_add] at hx
      simp only [can,topThread,dif_pos htop,rowClass_add,rowClass_neg]
      rw [hres,← hx]
      change _ = (_ + rowClass (Φ (vertex x.val) (vertex η) htop)) + -rowClass (Φ (vertex x.val) (vertex η) htop)
      abel
    · simp only [Ψ,dif_neg hh]
  refine ⟨⟨η,Ψ,(shiftThread η hΦ g).congr_rows he⟩,rfl,?_⟩
  exact fun n => ⟨(hη n).le,fun x => hΨ n ⟨x.val,x.prop.trans (hη n).le⟩ x.prop⟩

/-- Lemma 7.3, countable closure of `T(Φ)` at a regular uncountable κ. -/
theorem Thread.countably_closed {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hu : ℵ₀ < κ)
    {Φ : Total κ.ord.toType A} (hΦ : TwoCoherent Φ) (t : ℕ → Thread Φ) (ht : Antitone t) :
    ∃ p : Thread Φ, ∀ n, p ≤ t n := by
  let a : ULift.{u} ℕ → κ.ord.toType := fun n => (t n.down).height
  have hs : #(range a) < κ := mk_range_le.trans_lt (by simpa using hu)
  obtain ⟨η,hη⟩ := Extraction.exists_strict_bound hκ hs
  obtain ⟨p,_,hp⟩ := Thread.lower_at hΦ t ht η (fun n => hη _ ⟨⟨n⟩,rfl⟩)
  exact ⟨p,hp⟩

/-- The conditions of height at least a prescribed vertex are dense in `T(Φ)`. -/
theorem Thread.unbounded_heights [NoMaxOrder K] (hΦ : TwoCoherent Φ) (p : Thread Φ) (β : K) :
    ∃ q ≤ p, β ≤ q.height := by
  obtain ⟨η,hη⟩ := exists_gt (max β p.height)
  obtain ⟨q,hq,hqp⟩ := Thread.lower_at hΦ (fun _ => p) (fun _ _ _ => le_rfl) η
    (fun _ => (le_max_right _ _).trans_lt hη)
  exact ⟨q,hqp 0,hq ▸ (le_max_left _ _).trans hη.le⟩

end Threading
