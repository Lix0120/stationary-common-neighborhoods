import StationaryPH.Square.OrderHistory

namespace Square.Jensen
open Set Forcing Forcing.SetFormula FirstOrder
open Auxiliary (order orderHistory order_below)
open Constructible (ordinal)
open RudHistory (field eval_field)
open scoped Ordinal
universe u
noncomputable section
namespace CanonicalOrder
open Term

/-- Jensen's order on L, as a relation on material sets. -/
def before (x y : ZFSet.{u}) : Prop := ∃ ξ : Ordinal.{u}, ZFSet.pair x y ∈ order ξ

theorem before_iff {x y : ZFSet.{u}} {ξ : Ordinal.{u}} (hy : y ∈ aux ξ) :
    before x y ↔ ZFSet.pair x y ∈ order ξ := by
  refine ⟨?_,fun h => ⟨ξ,h⟩⟩
  rintro ⟨θ,h⟩
  rcases le_total ξ θ with le | le
  · exact (order_below le hy).1 h
  · exact Auxiliary.order_mono le h

theorem wellOrder (α : Ordinal.{u}) : IsWellOrder (level α).toSet (fun x y => before x.1 y.1) := by
  rw [← aux_omega_mul α]
  have e : (fun x y : (aux (ω*α)).toSet => before x.1 y.1) = FiniteClosure.rel (order (ω*α)) (aux (ω*α)) :=
    funext fun _ => funext fun y => propext (before_iff y.2)
  rw [e]
  exact Auxiliary.wellOrder _

private theorem earlier {α : Ordinal.{u}} {x : ZFSet.{u}} (hx : x ∈ level α) : ∃ ξ < ω*α, x ∈ aux ξ := by
  rcases eq_or_lt_of_le (Ordinal.zero_le α) with e | h
  · rw [← e,level_zero] at hx
    exact (ZFSet.not_mem_empty _ hx).elim
  · exact (mem_aux_limit (Ordinal.isLimit_mul_left Ordinal.isLimit_omega0 h)).1 (aux_omega_mul α ▸ hx)

private def testRel : Delta (Option (Fin 2))  := (simple_mem.{u}
    ((Term.bound.orderedPair (Term.var (some (1 : Fin 2)))).simple)
    ((field true (.var (some (0 : Fin 2)))).simple)).choose

private theorem testRel_spec (s y z : ZFSet.{u}) :
    testRel.{u}.eval (env ![s,y] z) ↔ ZFSet.pair z y ∈ Auxiliary.part true s := by
  have h := (simple_mem ((Term.bound.orderedPair (Term.var (some (1 : Fin 2)))).simple)
    ((field true (.var (some (0 : Fin 2)))).simple)).choose_spec (env ![s,y] z)
  dsimp only at h
  rw [Term.eval_orderedPair,eval_field] at h
  exact h

private def predTerm : Term (Fin 2) := (field false (Term.var 0)).separate testRel.{u}

private def pred (s x : ZFSet.{u}) := predTerm.{u}.eval ![s,x]

def HasPredecessors (x p : ZFSet.{u}) : Prop := ∀ z, z ∈ p ↔ before z x

private theorem has_pred {ξ : Ordinal.{u}} {x : ZFSet.{u}} (hx : x ∈ aux ξ) :
    HasPredecessors x (pred (ZFSet.pair (aux ξ) (order ξ)) x) := by
  intro z
  rw [before_iff hx]
  unfold pred predTerm
  rw [mem_separate,eval_field,testRel_spec]
  simp only [Term.eval,Matrix.cons_val_zero,Auxiliary.part_pair]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨a,ha,b,_,e⟩ := ZFSet.mem_prod.1 (Auxiliary.order_subset_prod _ h)
  exact (ZFSet.pair_inj.1 e).1.symm ▸ ha

theorem predecessors_unique {x p q : ZFSet.{u}} (hp : HasPredecessors x p) (hq : HasPredecessors x q) :
    p = q := ZFSet.ext fun z => (hp z).trans (hq z).symm

theorem predecessors_mem {α : Ordinal.{u}} {x : ZFSet.{u}} (hx : x ∈ level α) :
    ∃ p ∈ level α, HasPredecessors x p := by
  obtain ⟨ξ,lt,h⟩ := earlier hx
  let s := ZFSet.pair (aux ξ) (order ξ)
  have hs : s ∈ level α := orderHistory.state_mem lt
  exact ⟨pred s x,Closed.term (level_closed α) predTerm ![s,x] (fun i => by fin_cases i <;> assumption),has_pred h⟩

private theorem bTrans {ι : Type} (i : ι) : Bounded (fun v : ι → ZFSet.{u} => (v i).IsTransitive) :=
  Bounded.all i (simple_subset (simple_var none) (simple_var (some i)))

private theorem bOrdinal {ι : Type} (i : ι) : Bounded (fun v : ι → ZFSet.{u} => (v i).IsOrdinal) :=
  ((bTrans i).conj (Bounded.all i (bTrans none))).congr fun _ => ZFSet.isOrdinal_iff_forall_mem_isTransitive.symm

private def property (v : Fin 5 → ZFSet.{u}) : Prop :=
  (v 1).IsOrdinal ∧ (orderHistory.valid (v 0) (v 1) ∧ v 2 = orderHistory.previous (v 0) (v 1)) ∧
  v 3 ∈ Auxiliary.part false (v 2) ∧ v 4 = pred (v 2) (v 3)

set_option maxHeartbeats 900000 in
private theorem bProperty : Bounded (property.{u}) := by
  let r : Fin 3 → Fin 5 := ![0,1,2]
  have h := orderHistory.{u}.bounded_history.map r
  have hx := simple_mem (simple_var (3 : Fin 5)) ((field false (Term.var (2 : Fin 5))).simple)
  have hp := simple_eq (simple_var (4 : Fin 5)) ((predTerm.{u}.map ![(2 : Fin 5),3]).simple)
  refine ((bOrdinal (1 : Fin 5)).conj (h.conj (hx.conj hp))).congr fun v => ?_
  have e : (predTerm.{u}.map ![(2 : Fin 5),3]).eval v = pred (v 2) (v 3) := by
    apply (eval_map _ _ _).trans
    apply congrArg predTerm.eval
    funext j; fin_cases j <;> rfl
  rw [show (field false (Term.var (2 : Fin 5))).eval v = Auxiliary.part false (v 2) from eval_field _ _ _,e]
  rfl

private def projections : Fin 5 → Term (Fin 3) :=
  ![field false (.var 0),field false (field true (.var 0)),field true (field true (.var 0)),.var 1,.var 2]

/-- The bounded matrix for the graph of the initial-segment function. -/
def matrix : Delta (Fin 3) := (bProperty.{u}.subst (fun j v => (projections j).eval v) (fun j => (projections j).simple)).choose

set_option maxHeartbeats 1200000 in
private theorem matrix_iff (w x p : ZFSet.{u}) : matrix.{u}.eval ![w,x,p] ↔
    property ![Auxiliary.part false w,Auxiliary.part false (Auxiliary.part true w),
      Auxiliary.part true (Auxiliary.part true w),x,p] := by
  apply ((bProperty.{u}.subst (fun j v => (projections j).eval v) (fun j => (projections j).simple)).choose_spec _).trans
  apply iff_of_eq; apply congrArg property
  funext i
  fin_cases i
  · exact eval_field _ _ _
  · exact (eval_field _ _ _).trans (congrArg _ (eval_field _ _ _))
  · exact (eval_field _ _ _).trans (congrArg _ (eval_field _ _ _))
  · rfl
  · rfl

set_option maxHeartbeats 900000 in
/-- Jensen, Corollary 2.5. A single existential over a bounded formula defines the
set of all predecessors of x, uniformly over Jα. -/
theorem predecessors_iff {α : Ordinal.{u}} {x p : ZFSet.{u}} (hx : x ∈ level α) :
    (∃ w ∈ level α, matrix.{u}.eval ![w,x,p]) ↔ HasPredecessors x p := by
  constructor
  · rintro ⟨w,_,hw⟩
    obtain ⟨oi,⟨valid,he⟩,hx,eq⟩ := (matrix_iff _ _ _).1 hw
    let i := Auxiliary.part false (Auxiliary.part true w)
    have ei : i = ordinal i.rank := (Constructible.ordinal_rank_eq oi).symm
    change orderHistory.valid (Auxiliary.part false w) i at valid
    change Auxiliary.part true (Auxiliary.part true w) = orderHistory.previous (Auxiliary.part false w) i at he
    rw [ei] at valid he
    have e := he.trans (orderHistory.eq_state valid)
    change Auxiliary.part true (Auxiliary.part true w) = ZFSet.pair (aux i.rank) (order i.rank) at e
    change x ∈ Auxiliary.part false (Auxiliary.part true (Auxiliary.part true w)) at hx
    rw [e,Auxiliary.part_pair] at hx
    change p = pred (Auxiliary.part true (Auxiliary.part true w)) x at eq
    rw [eq,e]
    exact has_pred hx
  · intro hp
    obtain ⟨ξ,lt,h⟩ := earlier hx
    let i := ordinal ξ
    let g := orderHistory.graph ξ
    let s := ZFSet.pair (aux ξ) (order ξ)
    have hg : g ∈ level α := orderHistory.graph_mem lt
    have hi : i ∈ level α := (ordinal_mem_level _ _).2 lt
    have hs : s ∈ level α := orderHistory.state_mem lt
    refine ⟨ZFSet.pair g (ZFSet.pair i s),Closed.pairCode (level_closed _) hg (Closed.pairCode (level_closed _) hi hs),
      (matrix_iff _ _ _).2 ?_⟩
    simp only [Auxiliary.part_pair,Bool.false_eq_true,if_false,if_true]
    change i.IsOrdinal ∧ (orderHistory.valid g i ∧ s = orderHistory.previous g i) ∧ x ∈ Auxiliary.part false s ∧ p = pred s x
    exact ⟨Constructible.ordinal_isOrdinal _,⟨orderHistory.valid_graph ξ,(orderHistory.eq_state (orderHistory.valid_graph ξ)).symm⟩,
      by simpa only [s,Auxiliary.part_pair] using h,predecessors_unique hp (has_pred h)⟩

end CanonicalOrder
end
end Square.Jensen
