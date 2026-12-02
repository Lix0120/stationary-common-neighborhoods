import StationaryPH.Square.ExpressionCodes

namespace Square.Jensen.Expression
open Set Extraction.InternalSets Term
open Auxiliary (part)
open RudHistory (field eval_field)
open private FiniteClosure.bOr FiniteClosure.finiteEx from StationaryPH.Square.OrderFormula

universe u
noncomputable section

private def nodeTerm {ι : Type} (k : Basis) (a b c : Term ι) :=
  (natTerm a (FiniteClosure.index k + 1)).orderedPair (a.orderedPair (b.orderedPair c))

private theorem eval_nodeTerm {ι : Type} (k : Basis) (a b c : Term ι) (v : ι → ZFSet.{u}) :
    (nodeTerm k a b c).eval v = nodeCode k (a.eval v) (b.eval v) (c.eval v) := by
  simp only [nodeTerm,eval_orderedPair,eval_natTerm,nodeCode,opTag]

private theorem bounded_row : Bounded (fun v : Fin 3 → ZFSet.{u} => row (v 0) (v 1) (v 2)) := by
  let d : Term (Fin 3) := .var 0
  let h : Term (Fin 3) := .var 1
  let s := field false (Term.var (2 : Fin 3))
  let x := field true (Term.var (2 : Fin 3))
  have leaf := (simple_eq (field false s).simple d.empty.simple).conj
    (simple_eq x.simple (d.app (field true s)).simple)
  let A := Option (Option (Option (Fin 3)))
  let a : Term A := .var (some (some none))
  let b : Term A := .var (some none)
  let c : Term A := .var none
  let up (i : Fin 3) : A := some (some (some i))
  let op : Fin 3 → Term A := ![field true a,field true b,field true c]
  have branch (k : Basis) := (simple_eq (s.map up).simple (nodeTerm k (field false a) (field false b) (field false c)).simple).conj
    (simple_eq (x.map up).simple (k.term.substitute op).simple)
  have quant (k : Basis) := h.simple.exists_mem id (h.simple.exists_mem some (h.simple.exists_mem (fun j => some (some j)) (branch k)))
  refine (FiniteClosure.bOr leaf (FiniteClosure.finiteEx 0 quant)).congr fun v => ?_
  have equation (k : Basis) (v' : A → ZFSet.{u}) : (k.term.substitute op).eval v' =
      k.eval (part true (a.eval v')) (part true (b.eval v')) (part true (c.eval v')) := by
    apply (eval_substitute _ _ _).trans (congrArg k.term.eval ?_)
    funext i; fin_cases i <;> exact eval_field _ _ _
  simp only [row,d,h,s,x,Term.eval_empty,Term.eval_app,eval_field,Term.eval,eval_nodeTerm,
    equation,eval_map,a,b,c,Function.comp_apply,env,up,Option.elim_some,Option.elim_none]
  rfl

theorem bounded_valid : Bounded (fun v : Fin 2 → ZFSet.{u} => valid (v 0) (v 1)) := by
  have h := bounded_row.{u}.map ![some (0 : Fin 2),some 1,none]
  exact Bounded.all 1 h

/-- A bounded formula verifies an evaluation of a coded expression. -/
def valueMatrix : Delta (Fin 4) := ((bounded_valid.{u}.map ![(0 : Fin 4),1]).conj
  (simple_mem ((Term.orderedPair (Term.var (2 : Fin 4)) (.var 3)).simple) (simple_var 1))).choose

theorem eval_valueMatrix (d h t x : ZFSet.{u}) :
    valueMatrix.{u}.eval ![d,h,t,x] ↔ valid d h ∧ ZFSet.pair t x ∈ h := by
  apply (((bounded_valid.{u}.map ![(0 : Fin 4),1]).conj
    (simple_mem ((Term.orderedPair (Term.var (2 : Fin 4)) (.var 3)).simple) (simple_var 1))).choose_spec _).trans
  dsimp only; rw [Term.eval_orderedPair]; rfl

/-- The value of any finite basis expression has a uniform Σ₁ definition over
every nonempty rudimentarily closed set. -/
theorem value_iff {W : Set ZFSet.{u}} (c : Closed W) (nw : W.Nonempty) {ι : Type} (v w : ι → ZFSet.{u})
    (hv : ∀ i, v i ∈ W) (hw : ∀ i, w i ∈ W) (d : ZFSet.{u}) (hd : ∀ i, valueAt d (v i) = w i) (t : Expression ι) (x : ZFSet.{u}) :
    (∃ h ∈ W, valueMatrix.{u}.eval ![d,h,t.material v,x]) ↔ t.eval w = x :=
  (exists_congr fun h => and_congr_right' (eval_valueMatrix d h _ x)).trans
    (eval_iff_certificate c nw v w hv hw d hd t x)

end
end Square.Jensen.Expression
