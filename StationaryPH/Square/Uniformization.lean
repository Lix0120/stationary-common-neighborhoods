import StationaryPH.Square.InitialSegments

namespace Square.Jensen
open Set Function
open Auxiliary (part part_pair)
open RudHistory (field eval_field)
open CanonicalOrder (before HasPredecessors)
universe u
noncomputable section
namespace Uniformization
attribute [local irreducible] CanonicalOrder.matrix Auxiliary.part
open Term

private theorem part_mem {α : Ordinal.{u}} {p : ZFSet.{u}} (b : Bool) (hp : p ∈ level α) :
    part b p ∈ level α := by
  have h := Closed.term (level_closed α) (field b (Term.var (0 : Fin 1))) ![p] (fun i => by fin_cases i; exact hp)
  rw [eval_field] at h
  exact h

private def eligible {ι : Type} (φ : Delta (Option (Option ι))) (v : ι → ZFSet.{u}) (z : ZFSet.{u}) : Prop :=
  z = ZFSet.pair (part false z) (part true z) ∧ φ.eval (env (env v (part false z)) (part true z))

private theorem eligible_pair {ι : Type} (φ : Delta (Option (Option ι))) (v : ι → ZFSet.{u}) (x w : ZFSet.{u}) :
    eligible φ v (ZFSet.pair x w) ↔ φ.eval (env (env v x) w) := by simp [eligible,part_pair]

private theorem bEligible {ι σ : Type} [Fintype σ] (φ : Delta (Option (Option ι))) (v : ι → σ) (z : Term σ) :
    Bounded (fun w : σ → ZFSet.{u} => eligible φ (w ∘ v) (z.eval w)) := by
  let x := field false z
  let y := field true z
  let e : Option (Option ι) → Term σ := fun j => j.elim y (fun t => t.elim x (fun i => .var (v i)))
  have p := bounded_subst φ (fun j w => (e j).eval w) (fun i => (e i).simple)
  refine ((simple_eq z.simple (x.orderedPair y).simple).conj p).congr fun w => ?_
  rw [eval_orderedPair]
  have ep : (fun j => (e j).eval w) = env (env (w ∘ v) (part false (z.eval w))) (part true (z.eval w)) := by
    funext j
    rcases j with _ | (_ | j)
    · exact eval_field _ _ _
    · exact eval_field _ _ _
    · rfl
  rw [ep,show x.eval w = part false (z.eval w) from eval_field _ _ _,
    show y.eval w = part true (z.eval w) from eval_field _ _ _]
  rfl

private def good {ι : Type} (φ : Delta (Option (Option ι))) (v : ι → ZFSet.{u}) (y t : ZFSet.{u}) : Prop :=
  let z := part false t
  let p := part false (part true t)
  let g := part true (part true t)
  y = part false z ∧ eligible φ v z ∧ CanonicalOrder.matrix.{u}.eval ![g,z,p] ∧
    ∀ k ∈ p, ¬eligible φ v k

private theorem bGood {ι : Type} [Fintype ι] (φ : Delta (Option (Option ι))) :
    Bounded (fun a : Option (Option ι) → ZFSet.{u} => good φ (fun i => a (some (some i))) (a (some none)) (a none)) := by
  let up (i : ι) : Option (Option ι) := some (some i)
  let z : Term (Option (Option ι)) := field false bound
  let p : Term (Option (Option ι)) := field false (field true bound)
  let g : Term (Option (Option ι)) := field true (field true bound)
  let e : Fin 3 → Term (Option (Option ι)) := ![g,z,p]
  have hy := simple_eq (simple_var (some none : Option (Option ι))) (field false z).simple
  have he := bEligible φ up z
  have hm := bounded_subst CanonicalOrder.matrix.{u} (fun j w => (e j).eval w) (fun i => (e i).simple)
  have hall := p.simple.all id (bEligible φ (some ∘ up) bound).neg
  refine (hy.conj (he.conj (hm.conj hall))).congr fun w => ?_
  have eq : (fun i => (e i).eval w) = ![g.eval w,z.eval w,p.eval w] := by funext i; fin_cases i <;> rfl
  rw [eq]
  simp only [good,z,g,p,eval_field,Term.bound,Term.eval]
  rfl

/-- A bounded matrix defining a Σ₁ uniformization over every Jα. -/
def matrix {ι : Type} [Fintype ι] (φ : Delta (Option (Option ι))) : Delta (Option (Option ι)) :=
  (bGood.{u} φ).choose

private theorem matrix_iff {ι : Type} [Fintype ι] (φ : Delta (Option (Option ι))) (v : ι → ZFSet.{u}) (y t : ZFSet.{u}) :
    (matrix.{u} φ).eval (env (env v y) t) ↔ good φ v y t := (bGood φ).choose_spec _

private theorem good_of_least {ι : Type} (φ : Delta (Option (Option ι))) {α : Ordinal.{u}} (v : ι → ZFSet.{u})
    (z : (level α).toSet) (hz : eligible φ v z.1)
    (least : ∀ k : (level α).toSet, eligible φ v k.1 → ¬before k.1 z.1) :
    ∃ t ∈ level α, good φ v (part false z.1) t := by
  obtain ⟨p,hp,hpp⟩ := CanonicalOrder.predecessors_mem z.2
  obtain ⟨g,hg,eq⟩ := (CanonicalOrder.predecessors_iff z.2).2 hpp
  refine ⟨ZFSet.pair z.1 (ZFSet.pair p g),Closed.pairCode (level_closed _) z.2 (Closed.pairCode (level_closed _) hp hg),?_⟩
  simp only [good,part_pair,Bool.false_eq_true,if_false,if_true]
  refine ⟨trivial,hz,eq,?_⟩
  exact fun k hk h => least ⟨k,level_transitive α _ hp hk⟩ h ((hpp k).1 hk)

private theorem least_of_good {ι : Type} (φ : Delta (Option (Option ι))) {α : Ordinal.{u}} (v : ι → ZFSet.{u})
    {y t : ZFSet.{u}} (ht : t ∈ level α) (h : good φ v y t) :
    ∀ k : (level α).toSet, eligible φ v k.1 → ¬before k.1 (part false t) := by
  intro k hk lt
  have hpp := (CanonicalOrder.predecessors_iff (part_mem false ht)).1
    ⟨_,part_mem true (part_mem true ht),h.2.2.1⟩
  exact h.2.2.2 _ ((hpp k.1).2 lt) hk

set_option maxHeartbeats 1200000 in
/-- Jensen, Lemma 2.7 in the membership language. The same bounded matrix selects one output
from each nonempty section of the given Σ₁ relation over Jα. -/
theorem uniformize {ι : Type} [Fintype ι] (φ : Delta (Option (Option ι))) (α : Ordinal.{u}) (v : ι → (level α).toSet) :
    (∀ y : (level α).toSet, (∃ d : (level α).toSet, (matrix.{u} φ).eval (env (env (fun i => (v i).1) y.1) d.1)) →
      ∃ w : (level α).toSet, φ.eval (env (env (fun i => (v i).1) y.1) w.1)) ∧
    ((∃ y w : (level α).toSet, φ.eval (env (env (fun i => (v i).1) y.1) w.1)) →
      ∃! y : (level α).toSet, ∃ d : (level α).toSet, (matrix.{u} φ).eval (env (env (fun i => (v i).1) y.1) d.1)) := by
  let w := fun i => (v i).1
  let R := fun x y : (level α).toSet => before x.1 y.1
  letI : IsWellOrder (level α).toSet R := CanonicalOrder.wellOrder α
  constructor
  · rintro y ⟨d,hd⟩
    have h := (matrix_iff φ w _ _).1 hd
    let z := part false d.1
    refine ⟨⟨part true z,part_mem true (part_mem false d.2)⟩,?_⟩
    rw [show y.1 = part false z from h.1]
    exact h.2.1.2
  · rintro ⟨y,d,hh⟩
    let s : Set (level α).toSet := {z | eligible φ w z.1}
    have n : s.Nonempty := ⟨⟨ZFSet.pair y.1 d.1,Closed.pairCode (level_closed _) y.2 d.2⟩,
      (eligible_pair _ _ _ _).2 hh⟩
    obtain ⟨z,hz,least⟩ := (IsWellFounded.wf (r := R)).has_min s n
    obtain ⟨t,ht,hg⟩ := good_of_least φ w z hz least
    refine ⟨⟨part false z.1,part_mem false z.2⟩,⟨⟨t,ht⟩,(matrix_iff _ _ _ _).2 hg⟩,?_⟩
    rintro b ⟨d,hd⟩
    have h : good φ w b.1 d.1 := (matrix_iff φ w b.1 d.1).1 hd
    let z' : (level α).toSet := ⟨part false d.1,part_mem false d.2⟩
    have hu : ∀ k : (level α).toSet, eligible φ w k.1 → ¬R k z' := least_of_good φ w d.2 h
    have hb : b.1 = part false z'.1 := h.1
    rcases trichotomous_of R z' z with lt | eq | lt
    · exact False.elim (least z' h.2.1 lt)
    · apply Subtype.ext
      exact hb.trans (congrArg (fun j : (level α).toSet => part false j.1) eq)
    · exact False.elim (hu z hz lt)

end Uniformization
end
end Square.Jensen
