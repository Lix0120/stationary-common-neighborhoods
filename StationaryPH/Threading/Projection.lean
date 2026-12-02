import StationaryPH.Threading.Forcing
import StationaryPH.Descent.Closed

namespace Threading

open Set Cardinal Extraction
universe u v w
variable {K : Type u} [LinearOrder K] {A : Type v} [AddCommGroup A]

/-- The conditions of the forcing adding the two-coherent family. -/
structure Approx (K : Type u) [LinearOrder K] (A : Type v) [AddCommGroup A] where
  height : K
  rows : Two (Iic height) A
  coherent : TwoCoherent rows

structure Approx.Extends (p q : Approx K A) : Prop where
  height : q.height ≤ p.height
  rows : ∀ (a b : Iic q.height) (hab : a.val < b.val),
    p.rows ⟨a.val,a.prop.trans height⟩ ⟨b.val,b.prop.trans height⟩ hab = q.rows a b hab

instance : PartialOrder (Approx K A) where
  le := Approx.Extends
  le_refl p := ⟨le_rfl,fun _ _ _ => rfl⟩
  le_trans p q r hp hq := ⟨hq.height.trans hp.height,fun a b hab =>
    (hp.rows ⟨a.val,a.prop.trans hq.height⟩ ⟨b.val,b.prop.trans hq.height⟩ hab).trans (hq.rows a b hab)⟩
  le_antisymm p q hp hq := by
    obtain ⟨h₁,hr₁⟩ := hp
    have e := le_antisymm hq.height h₁
    cases p with | mk x f hf =>
      cases q with | mk y g hg =>
        change x = y at e
        subst y
        have he : f = g := funext fun a => funext fun b => funext (hr₁ a b)
        subst g
        rfl

/-- Equal-height conditions `(s,t)`, where `t` trivializes `s`. -/
structure Paired (K : Type u) [LinearOrder K] (A : Type v) [AddCommGroup A] where
  condition : Approx K A
  rows : One (Iic condition.height) A
  thread : Trivializes condition.rows rows

structure Paired.Extends (p q : Paired K A) : Prop where
  condition : p.condition ≤ q.condition
  rows : ∀ a : Iic q.condition.height, p.rows ⟨a.val,a.prop.trans condition.height⟩ = q.rows a

instance : PartialOrder (Paired K A) where
  le := Paired.Extends
  le_refl p := ⟨le_rfl,fun _ => rfl⟩
  le_trans p q r hp hq := ⟨hp.condition.trans hq.condition,fun a =>
    (hp.rows ⟨a.val,a.prop.trans hq.condition.height⟩).trans (hq.rows a)⟩
  le_antisymm p q hp hq := by
    obtain ⟨h₁,hr₁⟩ := hp
    have e := le_antisymm h₁ hq.condition
    cases p with | mk x f hf =>
      cases q with | mk y g hg =>
        change x = y at e
        subst y
        have he : f = g := funext hr₁
        subst g
        rfl

theorem Paired.projection_onto : Function.Surjective (condition : Paired K A → Approx K A) :=
  fun p => ⟨⟨p,topThread p.rows,topThread_trivializes p.rows p.coherent⟩,rfl⟩

theorem Paired.projection_mono : Monotone (condition : Paired K A → Approx K A) := fun _ _ h => h.condition

private def globalOne (p : Approx K A) : One (univ : Set K) A := fun a =>
  if h : a.val ≤ p.height then topThread p.rows ⟨a.val,h⟩ else 0

private def globalTwo (p : Approx K A) : Total K A := fun a b hab =>
  if hb : b.val ≤ p.height then p.rows ⟨a.val,hab.le.trans hb⟩ ⟨b.val,hb⟩ hab else -globalOne p a

private theorem globalTwo_coherent (p : Approx K A) : TwoCoherent (globalTwo p) := by
  apply Trivializes.coherent (Ψ := globalOne p)
  intro a b hab
  by_cases hb : b.val ≤ p.height
  · simpa only [globalTwo,globalOne,dif_pos hb,dif_pos (hab.le.trans hb)] using
      topThread_trivializes p.rows p.coherent ⟨a.val,hab.le.trans hb⟩ ⟨b.val,hb⟩ hab
  · simp [globalTwo,hb,show globalOne p b = 0 by simp [globalOne,hb]]

/-- The projection lifts every end extension of the first coordinate. -/
theorem Paired.projection_lift (p : Paired K A) (s : Approx K A) (hs : s ≤ p.condition) :
    ∃ q ≤ p, q.condition = s := by
  rcases lt_or_eq_of_le hs.height with h | h
  · let Φ := globalTwo s
    let t : Thread Φ := ⟨p.condition.height,p.rows,fun a b hab => by
      change rowClass (globalTwo s _ _ hab) = _
      rw [globalTwo,dif_pos (b.prop.trans hs.height),hs.rows a b hab]
      exact p.thread a b hab⟩
    obtain ⟨q,hq,hqt⟩ := Thread.lower_at (globalTwo_coherent s) (fun _ => t) (fun _ _ _ => le_rfl) s.height
      (fun _ => h)
    obtain ⟨γ,f,hf⟩ := q
    dsimp only at hq
    subst γ
    have hft : Trivializes s.rows f := by
      intro a b hab
      have hh := hf a b hab
      change rowClass (globalTwo s _ _ hab) = _ at hh
      rwa [globalTwo,dif_pos (show b.val ≤ s.height from b.prop)] at hh
    exact ⟨⟨s,f,hft⟩,⟨hs,(hqt 0).rows⟩,rfl⟩
  · have he : s = p.condition := by
      apply le_antisymm hs
      refine ⟨h.ge,fun a b hab => ?_⟩
      exact (hs.rows ⟨a.val,a.prop.trans h.ge⟩ ⟨b.val,b.prop.trans h.ge⟩ hab).symm
    exact ⟨p,le_rfl,he.symm⟩

end Threading
