import StationaryPH.Square.PredicateDelta
import StationaryPH.Square.BasisExpressions

namespace Square.Jensen.PredicateDelta
open Set
universe u
noncomputable section
open Term

/-- The values on which a bounded formula examines its extra predicate. -/
def queried {ι : Type} : PredicateDelta ι → (ι → ZFSet.{u}) → ZFSet.{u} → Prop
  | .pure _, _, _ => False
  | .atom i, v, z => z = v i
  | .neg φ,v,z => φ.queried v z
  | .conj φ ψ,v,z => φ.queried v z ∨ ψ.queried v z
  | .all i φ,v,z => ∃ x ∈ v i, φ.queried (env v x) z

theorem queried_map {ι σ : Type} (φ : PredicateDelta ι) (r : ι → σ) (v : σ → ZFSet.{u}) (z : ZFSet.{u}) :
    (φ.map r).queried v z ↔ φ.queried (v ∘ r) z := by
  induction φ generalizing σ with
  | pure => rfl
  | atom => rfl
  | neg _ h => exact h _ _
  | conj _ _ h k => exact or_congr (h _ _) (k _ _)
  | all _ _ h => simp only [map,queried,h,env_comp_map,Function.comp_apply]

private def join {ι : Type} (a b : Term ι) := (Term.pair a b).sUnion

private theorem mem_join {ι : Type} (a b : Term ι) (v : ι → ZFSet.{u}) (z : ZFSet.{u}) :
    z ∈ (join a b).eval v ↔ z ∈ a.eval v ∨ z ∈ b.eval v := by
  simp only [join,Term.eval_sUnion,Term.eval,ZFSet.mem_sUnion,ZFSet.mem_pair]
  exact ⟨fun ⟨_,h,hz⟩ => h.elim (fun e => Or.inl (e ▸ hz)) (fun e => Or.inr (e ▸ hz)),
    fun h => h.elim (fun hz => ⟨_,Or.inl rfl,hz⟩) (fun hz => ⟨_,Or.inr rfl,hz⟩)⟩

def queryTerm {ι : Type} (d : Term ι) : PredicateDelta ι → Term ι
  | .pure _ => d.empty
  | .atom i => (Term.var i).singleton
  | .neg φ => φ.queryTerm d
  | .conj φ ψ => join (φ.queryTerm d) (ψ.queryTerm d)
  | .all i φ => .union (.var i) (φ.queryTerm d.lift)

theorem mem_queryTerm {ι : Type} (φ : PredicateDelta ι) (d : Term ι) (v : ι → ZFSet.{u}) (z : ZFSet.{u}) :
    z ∈ (φ.queryTerm d).eval v ↔ φ.queried v z := by
  induction φ with
  | pure => simp [queryTerm,queried]
  | atom => simp only [queryTerm,eval_singleton,ZFSet.mem_singleton]; rfl
  | neg _ h => exact h _ _
  | conj _ _ h k => exact (mem_join _ _ _ _).trans (or_congr (h _ _) (k _ _))
  | all _ _ h => simpa only [queryTerm,mem_eval_union,queried] using exists_congr fun x => and_congr_right' (h d.lift (env v x))

def testTerm {ι : Type} (d e : Term ι) : PredicateDelta ι → Term ι
  | .pure φ => φ.test d
  | .atom i => (Term.var i).testMem e
  | .neg φ => d.neg (φ.testTerm d e)
  | .conj φ ψ => (φ.testTerm d e).inter (ψ.testTerm d e)
  | .all i φ => d.neg (.union (.var i) (d.lift.neg (φ.testTerm d.lift e.lift)))

theorem mem_testTerm {ι : Type} (A : Set ZFSet.{u}) (φ : PredicateDelta ι) (d e : Term ι) (v : ι → ZFSet.{u})
    (agree : ∀ z, φ.queried v z → (z ∈ e.eval v ↔ z ∈ A)) : ∅ ∈ (φ.testTerm d e).eval v ↔ φ.eval A v := by
  induction φ with
  | pure p => exact p.mem_test _ _
  | atom i => exact (mem_testMem _ _ _).trans (agree (v i) rfl)
  | neg _ h => exact (mem_neg _ _ _).trans (not_congr (h d e v agree))
  | conj _ _ h k => exact (mem_inter _ _ _ _).trans (and_congr (h _ _ _ (fun z hz => agree z (Or.inl hz))) (k _ _ _ (fun z hz => agree z (Or.inr hz))))
  | all i φ h =>
    simp only [testTerm,mem_neg,mem_eval_union,mem_neg,not_exists,not_and,not_not,eval]
    refine forall_congr' fun x => forall_congr' fun hx => h d.lift e.lift (env v x) ?_
    intro z hz
    exact (iff_of_eq (congrArg (fun s : ZFSet.{u} => z ∈ s) (eval_lift e (env v x)))).trans (agree z ⟨x,hx,hz⟩)

/-- The two finite basis expressions for the support and truth of a bounded formula. -/
def queryExpression {n : ℕ} (φ : PredicateDelta (Fin n)) : Expression (Fin (n+1)) :=
  Expression.ofTerm ((φ.map Fin.succ).queryTerm (.var 0)) 0

def testExpression {n : ℕ} (φ : PredicateDelta (Fin n)) : Expression (Fin (n+1)) :=
  Expression.ofTerm ((φ.map Fin.succ).testTerm (.var 0) (.var 0)) 0

theorem mem_queryExpression {n : ℕ} (φ : PredicateDelta (Fin n)) (v : Fin n → ZFSet.{u}) (z : ZFSet.{u}) :
    z ∈ (queryExpression φ).eval (Fin.cons ∅ v) ↔ φ.queried v z := by
  rw [queryExpression,Expression.eval_ofTerm,mem_queryTerm,queried_map]
  exact Iff.rfl

theorem mem_testExpression {n : ℕ} (A : Set ZFSet.{u}) (φ : PredicateDelta (Fin n)) (v : Fin n → ZFSet.{u}) (E : ZFSet.{u})
    (agree : ∀ z ∈ (queryExpression φ).eval (Fin.cons ∅ v), z ∈ E ↔ z ∈ A) :
    ∅ ∈ (testExpression φ).eval (Fin.cons E v) ↔ φ.eval A v := by
  rw [testExpression,Expression.eval_ofTerm]
  apply (mem_testTerm A _ _ _ _ ?_).trans ((φ.eval_map _ _ _).trans ?_)
  · intro z hz
    exact agree z ((mem_queryExpression _ _ _).2 ((queried_map φ Fin.succ (Fin.cons E v) z).1 hz))
  · rfl

end
end Square.Jensen.PredicateDelta
