import StationaryPH.Square.ExpressionTruth
import StationaryPH.Square.PredicateTerms

namespace Square.Jensen
open Set Extraction.InternalSets
open Auxiliary (part part_pair)
open RudHistory (field eval_field)
universe u
noncomputable section
namespace Satisfaction
open Term

/-- The extra register, at zero, holds the material section of the predicate. -/
def extend (d e : ZFSet.{u}) := Insert.insert (ZFSet.pair ∅ e) d

private def extendTerm {ι : Type} (d e : Term ι) : Term ι :=
  (Term.pair d ((d.empty.orderedPair e).singleton)).sUnion

private theorem eval_extendTerm {ι : Type} (d e : Term ι) (v : ι → ZFSet.{u}) :
    (extendTerm d e).eval v = extend (d.eval v) (e.eval v) := by
  apply ZFSet.ext; intro z
  simp only [extendTerm,Term.eval_sUnion,Term.eval,ZFSet.mem_sUnion,ZFSet.mem_pair,eval_singleton,eval_orderedPair,eval_empty,
    extend,ZFSet.mem_insert_iff,ZFSet.mem_singleton]
  constructor
  · rintro ⟨t,(rfl | rfl),h⟩
    · exact Or.inr h
    · exact Or.inl (ZFSet.mem_singleton.1 h)
  · rintro (rfl | h)
    · exact ⟨_,Or.inr rfl,ZFSet.mem_singleton.2 rfl⟩
    · exact ⟨_,Or.inl rfl,h⟩

private theorem bounded_eval {ι : Type} [Fintype ι] (d h c x : Term ι) : Bounded (fun v : ι → ZFSet.{u} =>
    Expression.valid (d.eval v) (h.eval v) ∧ ZFSet.pair (c.eval v) (x.eval v) ∈ h.eval v) := by
  let t : Fin 4 → Term ι := ![d,h,c,x]
  refine (bounded_subst Expression.valueMatrix.{u} (fun i v => (t i).eval v) (fun i => (t i).simple)).congr fun v => ?_
  have e : (fun i => (t i).eval v) = ![d.eval v,h.eval v,c.eval v,x.eval v] := by funext i; fin_cases i <;> rfl
  rw [e]; exact Expression.eval_valueMatrix _ _ _ _

private def iffF {ι : Type} (φ ψ : PredicateDelta ι) : PredicateDelta ι :=
  ((φ.conj ψ.neg).neg).conj ((ψ.conj φ.neg).neg)

private theorem eval_iffF {ι : Type} (A : Set ZFSet.{u}) (φ ψ : PredicateDelta ι) (v : ι → ZFSet.{u}) :
    (iffF φ ψ).eval A v ↔ (φ.eval A v ↔ ψ.eval A v) := by simp only [iffF,PredicateDelta.eval]; tauto

private def evals (code d q e h k t : ZFSet.{u}) : Prop :=
  (Expression.valid (extend d ∅) h ∧ ZFSet.pair (part false code) q ∈ h) ∧
  (Expression.valid (extend d e) k ∧ ZFSet.pair (part true code) t ∈ k) ∧ ∅ ∈ t

private theorem bEvals : Bounded (fun v : Fin 7 → ZFSet.{u} => evals (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  let d := Term.var (1 : Fin 7)
  let code := Term.var (0 : Fin 7)
  have hq := bounded_eval (extendTerm d d.empty) (Term.var 4) (field false code) (Term.var 2)
  have ht := bounded_eval (extendTerm d (.var 3)) (Term.var 5) (field true code) (Term.var 6)
  refine (hq.conj (ht.conj (simple_mem d.empty.simple (simple_var 6)))).congr fun _ => ?_
  simp only [evals,eval_extendTerm,eval_empty,d,code,eval_field,Term.eval]

private def check : PredicateDelta (Fin 7) := (PredicateDelta.pure bEvals.{u}.choose).conj
  (.all 2 (iffF (.pure (.mem none (some 3))) (.atom none)))

private theorem eval_check (A : Set ZFSet.{u}) (C d q e h k t : ZFSet.{u}) :
    check.{u}.eval A ![C,d,q,e,h,k,t] ↔ evals C d q e h k t ∧ ∀ z ∈ q, (z ∈ e ↔ z ∈ A) := by
  simp only [check,PredicateDelta.eval,eval_iffF]
  exact and_congr (bEvals.choose_spec _) (Iff.rfl)

private abbrev five {ι : Type} (i : ι) : Option (Option (Option (Option (Option ι)))) := some (some (some (some (some i))))

/-- The bounded verification matrix for satisfaction. Its three arguments are a
set of witnesses, a formula code, and a material assignment. -/
def matrix : PredicateDelta (Fin 3) :=
  let w : Fin 3 := 0
  let r := ![five (1 : Fin 3),five 2,some (some (some (some none))),some (some (some none)),some (some none),some none,none]
  PredicateDelta.ex w (PredicateDelta.ex (some w) (PredicateDelta.ex (some (some w)) (PredicateDelta.ex (some (some (some w)))
    (PredicateDelta.ex (some (some (some (some w)))) (check.{u}.map r)))))

theorem eval_matrix (A : Set ZFSet.{u}) (w C d : ZFSet.{u}) : matrix.{u}.eval A ![w,C,d] ↔
    ∃ q ∈ w, ∃ e ∈ w, ∃ h ∈ w, ∃ k ∈ w, ∃ t ∈ w,
      ((Expression.valid (extend d ∅) h ∧ ZFSet.pair (part false C) q ∈ h) ∧
        (Expression.valid (extend d e) k ∧ ZFSet.pair (part true C) t ∈ k) ∧ ∅ ∈ t) ∧ ∀ z ∈ q, (z ∈ e ↔ z ∈ A) := by
  simp only [matrix,PredicateDelta.eval_ex,PredicateDelta.eval_map]
  apply exists_congr; intro q; apply and_congr_right; intro _
  apply exists_congr; intro e; apply and_congr_right; intro _
  apply exists_congr; intro h; apply and_congr_right; intro _
  apply exists_congr; intro k; apply and_congr_right; intro _
  apply exists_congr; intro t; apply and_congr_right; intro _
  let v := env (env (env (env (env ![w,C,d] q) e) h) k) t
  have eq : v ∘ ![five (1 : Fin 3),five 2,some (some (some (some none))),some (some (some none)),some (some none),some none,none] =
      ![C,d,q,e,h,k,t] := by funext i; fin_cases i <;> rfl
  rw [eq]; exact eval_check _ _ _ _ _ _ _ _

end Satisfaction
end
end Square.Jensen
