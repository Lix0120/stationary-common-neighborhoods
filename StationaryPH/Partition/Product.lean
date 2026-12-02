import StationaryPH.Partition.Basic
import Mathlib.SetTheory.Cardinal.Basic

namespace Partition

universe u v w

/-- Lemma 8.3 with the color set on `Q` given by the function type. -/
theorem PH.prod {P : Type u} {Q : Type v} [Preorder P] [Preorder Q] {n : ℕ} {C : Type w}
    (hp : PH P n C) (hq : PH Q n ((Fin (n + 1) → P) → C)) : PH (P × Q) n C := by
  intro c
  let d (q : Fin (n + 1) → Q) (p : Fin (n + 1) → P) := c (fun j => (p j, q j))
  obtain ⟨FQ, hQ, h, hh⟩ := hq d
  obtain ⟨FP, hP, i, hi⟩ := hp h
  let F (s : Tuple (P × Q) (n + 1)) := (FP (s.map Prod.fst), FQ (s.map Prod.snd))
  refine ⟨F, ⟨fun p => ⟨hP.1 p.1, hQ.1 p.2⟩, ?_⟩, i, ?_⟩
  · intro s t hst
    exact ⟨hP.2 _ _ (hst.map Prod.fst), hQ.2 _ _ (hst.map Prod.snd)⟩
  · intro f
    let p := fun j => FP ((f.map Prod.fst).face j)
    exact (congrFun (hh (f.map Prod.snd)) p).trans (hi (f.map Prod.fst))

open scoped Cardinal

/-- Lemma 8.3 for cardinals, with `τ = λ ^ |P^{n+1}|` in a common universe. -/
theorem PH.prod_cardinal {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    {n : ℕ} {κ : Cardinal.{w}} (hp : PH P n κ.out)
    (hq : PH Q n ((Cardinal.lift.{u} κ) ^ Cardinal.lift.{w} #(Fin (n + 1) → P)).out) :
    PH (P × Q) n κ.out := by
  apply hp.prod
  have hcard : #((Fin (n + 1) → P) → κ.out) =
      Cardinal.lift.{u} κ ^ Cardinal.lift.{w} #(Fin (n + 1) → P) := by
    rw [Cardinal.mk_arrow, Cardinal.mk_out]
  rw [← hcard] at hq
  let e := Cardinal.outMkEquiv (α := (Fin (n + 1) → P) → κ.out)
  intro c
  obtain ⟨F, hF, i, hi⟩ := hq (fun q => e.symm (c q))
  exact ⟨F, hF, e i, fun f => by simpa using congrArg e (hi f)⟩

end Partition
