import StationaryPH.Square.TruthMatrix

namespace Square.Jensen
open Set Function Extraction.InternalSets Forcing.SetFormula
universe u
noncomputable section

/-- An extra predicate is amenable when its intersection with each set in the structure is in the structure. -/
def Amenable (W A : Set ZFSet.{u}) : Prop := ∀ x ∈ W, x.sep (· ∈ A) ∈ W

namespace Satisfaction
open PredicateDelta
attribute [local irreducible] Auxiliary.part Expression.valueMatrix Satisfaction.matrix

/-- Registers 1,…,n give the parameters; register zero is reserved for the predicate section. -/
def assignment {n : ℕ} (v : Fin n → ZFSet.{u}) := graph (fun i : Fin n => natCode (i.val+1)) v

def label {n : ℕ} (i : Fin n) := natCode.{u} i.val

theorem label_injective {n : ℕ} : Injective (label.{u} (n := n)) := Coding.natCode_injective.comp Fin.val_injective

def code {n : ℕ} (φ : PredicateDelta (Fin n)) : ZFSet.{u} :=
  ZFSet.pair ((queryExpression φ).material label) ((testExpression φ).material label)

private theorem range_fin_succ {n : ℕ} (f : Fin (n+1) → ZFSet.{u}) :
    ZFSet.range f = Insert.insert (f 0) (ZFSet.range (fun i : Fin n => f i.succ)) := by
  apply ZFSet.ext; intro z
  simp only [ZFSet.mem_range,ZFSet.mem_insert_iff]
  constructor
  · rintro ⟨i,rfl⟩
    induction i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ i => exact Or.inr ⟨i,rfl⟩
  · rintro (rfl | ⟨i,rfl⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨i.succ,rfl⟩

theorem range_fin_mem {W : Set ZFSet.{u}} (hc : Closed W) (nW : W.Nonempty) {n : ℕ} (f : Fin n → ZFSet.{u}) (h : ∀ i, f i ∈ W) : ZFSet.range f ∈ W := by
  induction n with
  | zero =>
    have e : ZFSet.range f = ∅ := by
      apply ZFSet.ext; intro z
      exact ⟨fun h => (ZFSet.mem_range.1 h).choose.elim0,fun h => (ZFSet.not_mem_empty _ h).elim⟩
    rw [e]; exact Expression.natCode_mem_closed hc nW 0
  | succ n ih => rw [range_fin_succ]; exact Closed.insert hc (h 0) (ih _ (fun i => h i.succ))

theorem assignment_mem {W : Set ZFSet.{u}} (hc : Closed W) (nW : W.Nonempty) {n : ℕ} (v : Fin n → ZFSet.{u}) (h : ∀ i, v i ∈ W) : assignment v ∈ W :=
  range_fin_mem hc nW _ fun i => Closed.pairCode hc (Expression.natCode_mem_closed hc nW _) (h i)

theorem code_mem {W : Set ZFSet.{u}} (hc : Closed W) (nW : W.Nonempty) {n : ℕ} (φ : PredicateDelta (Fin n)) : code.{u} φ ∈ W :=
  Closed.pairCode hc (Expression.material_mem hc nW label (fun _ => Expression.natCode_mem_closed hc nW _) _)
    (Expression.material_mem hc nW label (fun _ => Expression.natCode_mem_closed hc nW _) _)

theorem extend_assignment {n : ℕ} (v : Fin n → ZFSet.{u}) (e : ZFSet.{u}) :
    extend (assignment v) e = graph label (Fin.cons e v) := by
  unfold extend assignment graph
  symm
  exact range_fin_succ (fun i : Fin (n+1) => ZFSet.pair (label i) ((Fin.cons e v : Fin (n+1) → ZFSet.{u}) i))

private theorem evaluation {W : Set ZFSet.{u}} (hc : Closed W) (nw : W.Nonempty) {n : ℕ} (v : Fin n → ZFSet.{u})
    (hv : ∀ i, v i ∈ W) (e : ZFSet.{u}) (he : e ∈ W) (t : Expression (Fin (n+1))) (x : ZFSet.{u}) :
    (∃ h ∈ W, Expression.valid (extend (assignment v) e) h ∧ ZFSet.pair (t.material label) x ∈ h) ↔ t.eval (Fin.cons e v) = x := by
  have hh (i : Fin (n+1)) : (Fin.cons e v : Fin (n+1) → ZFSet.{u}) i ∈ W := Fin.cases he hv i
  apply Expression.eval_iff_certificate hc nw label _ (fun _ => Expression.natCode_mem_closed hc nw _) hh
  intro i; rw [extend_assignment]; exact valueAt_graph (f := (Fin.cons e v : Fin (n+1) → ZFSet.{u})) label_injective i

private theorem expr_mem {ι : Type} {W : Set ZFSet.{u}} (c : Closed W) (v : ι → ZFSet.{u})
    (hv : ∀ i, v i ∈ W) (t : Expression ι) : t.eval v ∈ W := by
  induction t with
  | leaf i => exact hv i
  | node k a b t ha hb ht => exact Basis.of_closed c k ha hb ht

/-- A single existential over a bounded formula expresses bounded satisfaction,
uniformly over amenable rudimentarily closed transitive structures. -/
theorem truth {W A : Set ZFSet.{u}} (tr : Transitive W) (hc : Closed W) (nw : W.Nonempty) (am : Amenable W A)
    {n : ℕ} (φ : PredicateDelta (Fin n)) (v : Fin n → ZFSet.{u}) (hv : ∀ i, v i ∈ W) :
    (∃ d ∈ W, matrix.{u}.eval A ![d,code φ,assignment v]) ↔ φ.eval A v := by
  have h0 : (∅ : ZFSet.{u}) ∈ W := Expression.natCode_mem_closed hc nw 0
  let Q := (queryExpression φ).eval (Fin.cons ∅ v)
  have hQ : Q ∈ W := expr_mem hc _ (Fin.cases h0 hv) _
  have code0 : Auxiliary.part false (code φ) = (queryExpression φ).material label := Auxiliary.part_pair false _ _
  have code1 : Auxiliary.part true (code φ) = (testExpression φ).material label := Auxiliary.part_pair true _ _
  constructor
  · rintro ⟨d,hd,hm⟩
    obtain ⟨q,_,e,he,h,hh,k,hk,t,_,⟨⟨valq,memq⟩,⟨valt,memt⟩,truth⟩,agree⟩ := (eval_matrix _ _ _ _).1 hm
    rw [code0] at memq
    rw [code1] at memt
    have qeq := (evaluation hc nw v hv ∅ h0 (queryExpression φ) q).1 ⟨h,tr hd hh,valq,memq⟩
    have teq := (evaluation hc nw v hv e (tr hd he) (testExpression φ) t).1 ⟨k,tr hd hk,valt,memt⟩
    exact (mem_testExpression A φ v e (fun z hz => agree z (qeq ▸ hz))).1 (teq.symm ▸ truth)
  · intro yes
    let e := Q.sep (· ∈ A)
    have he := am Q hQ
    have agree (z) (hz : z ∈ Q) : z ∈ e ↔ z ∈ A := by simp [e,ZFSet.mem_sep,hz]
    let t := (testExpression φ).eval (Fin.cons e v)
    have ht : t ∈ W := expr_mem hc _ (Fin.cases he hv) _
    obtain ⟨h,hh,valq,memq⟩ := (evaluation hc nw v hv ∅ h0 (queryExpression φ) Q).2 rfl
    obtain ⟨k,hk,valt,memt⟩ := (evaluation hc nw v hv e he (testExpression φ) t).2 rfl
    let f : Fin 5 → ZFSet.{u} := ![Q,e,h,k,t]
    let d := ZFSet.range f
    have hd : d ∈ W := range_fin_mem hc nw f (fun i => by fin_cases i <;> assumption)
    have mem (j : Fin 5) : f j ∈ d := ZFSet.mem_range.2 ⟨j,rfl⟩
    refine ⟨d,hd,(eval_matrix A _ _ _).2 ⟨Q,mem 0,e,mem 1,h,mem 2,k,mem 3,t,mem 4,?_,agree⟩⟩
    rw [code0,code1]
    exact ⟨⟨valq,memq⟩,⟨valt,memt⟩,(mem_testExpression A φ v e agree).2 yes⟩

end Satisfaction
end
end Square.Jensen
