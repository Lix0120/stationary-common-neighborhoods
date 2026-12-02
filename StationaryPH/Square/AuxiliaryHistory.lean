import StationaryPH.Square.AuxiliaryHierarchy
import StationaryPH.Square.JensenCondensation
open scoped Ordinal

namespace Square.Jensen
open Set Forcing Forcing.SetFormula FirstOrder Extraction.InternalSets
open Constructible (ordinal mem_ordinal)
universe u
noncomputable section

def Term.substitute {ι τ : Type} (v : ι → Term τ) : Term ι → Term τ
  | .var a => v a
  | .pair a b => .pair (a.substitute v) (b.substitute v)
  | .diff a b => .diff (a.substitute v) (b.substitute v)
  | .union a b => .union (a.substitute v) (b.substitute (fun i => i.elim Term.bound (fun i => (v i).lift)))

theorem Term.eval_substitute {ι τ : Type} (v : ι → Term τ) (s : Term ι) (w : τ → ZFSet.{u}) :
    (s.substitute v).eval w = s.eval (fun i => (v i).eval w) := by
  induction s generalizing τ with
  | var => rfl
  | pair a b ha hb => simp only [substitute,eval,ha,hb]
  | diff a b ha hb => simp only [substitute,eval,ha,hb]
  | @union ι a b ha hb =>
    apply ZFSet.ext; intro z
    simp only [substitute,mem_eval_union,ha,hb]
    apply exists_congr; intro t
    apply and_congr_right; intro _
    have e : (fun i : Option ι => (i.elim Term.bound (fun i => (v i).lift)).eval (env w t)) = env (fun i => (v i).eval w) t := by
      funext i; cases i with
      | none => rfl
      | some i => exact Term.eval_lift _ _
    rw [e]

theorem Term.simple {ι : Type} [Fintype ι] (s : Term ι) : Simple (fun v : ι → ZFSet.{u} => s.eval v) := by
  let e := Fintype.equivFin ι
  have h := (s.code e).simple.map (e.symm : Fin (Fintype.card ι) → ι)
  have eq (v : ι → ZFSet.{u}) : (s.code e).eval (v ∘ e.symm) = s.eval v := by
    rw [Term.eval_code]; congr 1; funext i; exact congrArg v (e.symm_apply_apply i)
  exact funext eq ▸ h

namespace Auxiliary
open Term

def partTerm (b : Bool) : Term Unit := Term.coord b (.var ())

def part (b : Bool) (p : ZFSet.{u}) := (partTerm b).eval (fun _ => p)

private def field {ι : Type} (b : Bool) (p : Term ι) := (partTerm b).substitute (fun _ => p)

theorem part_pair (b : Bool) (x y : ZFSet.{u}) : part b (ZFSet.pair x y) = if b then y else x :=
  Term.eval_coord_pair b (.var ()) (fun _ => ZFSet.pair x y) x y rfl

private theorem eval_field {ι : Type} (b : Bool) (p : Term ι) (v : ι → ZFSet.{u}) :
    (field b p).eval v = part b (p.eval v) := Term.eval_substitute _ _ _

private theorem step_constant (x : ZFSet.{u}) : FiniteClosure.stepTerm.eval (fun _ => x) = FiniteClosure.step x := by
  apply congrArg FiniteClosure.stepTerm.eval; funext i; fin_cases i; rfl

/-- The union of the successors of the rows of g indexed below i. -/
private def previousTerm : Term (Fin 2) :=
  .union (.var 0) (.union ((field false Term.bound).one.inter ((field false Term.bound).testMem (Term.var (some 1))))
    ((FiniteClosure.stepTerm.substitute (fun _ => field true Term.bound)).lift))

def previous (g i : ZFSet.{u}) := previousTerm.eval ![g,i]

private theorem mem_previous {g i z : ZFSet.{u}} : z ∈ previous g i ↔
    ∃ p ∈ g, part false p ∈ i ∧ z ∈ FiniteClosure.step (part true p) := by
  simp only [previous,previousTerm,Term.mem_eval_union,Term.mem_inter,Term.eval_one,ZFSet.mem_singleton,
    Term.eval_lift,Term.eval_substitute]
  change (∃ p ∈ g, ∃ y, (y = ∅ ∧ y ∈ ((field false Term.bound).testMem (.var (some 1))).eval (env ![g,i] p)) ∧
    z ∈ FiniteClosure.stepTerm.eval (fun _ => (field true Term.bound).eval (env ![g,i] p))) ↔ _
  simp only [exists_prop,exists_and_left,exists_eq_left',Term.mem_testMem,eval_field,Term.bound,Term.eval,step_constant]
  constructor
  · rintro ⟨p,hp,y,⟨rfl,h⟩,hz⟩
    exact ⟨p,hp,(Term.mem_testMem _ _ _).1 h,hz⟩
  · rintro ⟨p,hp,h,hz⟩
    exact ⟨p,hp,∅,⟨rfl,(Term.mem_testMem _ _ _).2 (by rw [eval_field]; exact h)⟩,hz⟩

private theorem mem_aux {θ : Ordinal.{u}} {z : ZFSet.{u}} : z ∈ aux θ ↔ ∃ ξ < θ, z ∈ FiniteClosure.step (aux ξ) := by
  refine ⟨?_,fun ⟨ξ,h,hz⟩ => aux_mono (Order.succ_le_iff.2 h) ((aux_succ ξ).symm ▸ hz)⟩
  induction θ using Ordinal.limitRecOn with
  | H₁ => rw [aux_zero]; exact fun hz => (ZFSet.not_mem_empty _ hz).elim
  | H₂ θ _ => exact fun hz => ⟨θ,Order.lt_succ _,aux_succ θ ▸ hz⟩
  | H₃ θ lim _ =>
    rintro hz
    obtain ⟨i,hi,h⟩ := (mem_aux_limit lim).1 hz
    exact ⟨i,hi,FiniteClosure.subset_step _ h⟩

def valid (g a : ZFSet.{u}) : Prop :=
  (∀ i ∈ a, ∃ p ∈ g, part false p = i) ∧
    ∀ p ∈ g, part false p ∈ a → part true p = previous g (part false p)

private theorem previous_eq {θ : Ordinal.{u}} {g : ZFSet.{u}}
    (has : ∀ i < θ, ∃ p ∈ g, part false p = ordinal i)
    (eq : ∀ i < θ, ∀ p ∈ g, part false p = ordinal i → part true p = aux i) :
    previous g (ordinal θ) = aux θ := by
  apply ZFSet.ext; intro z
  rw [mem_previous,mem_aux]
  constructor
  · rintro ⟨p,hp,hi,hz⟩
    obtain ⟨i,lt,he⟩ := mem_ordinal.1 hi
    exact ⟨i,lt,eq i lt p hp he.symm ▸ hz⟩
  · rintro ⟨i,lt,hz⟩
    obtain ⟨p,hp,he⟩ := has i lt
    exact ⟨p,hp,he.symm ▸ mem_ordinal.2 ⟨i,lt,rfl⟩,(eq i lt p hp he).symm ▸ hz⟩

theorem eq_aux_of_valid {θ : Ordinal.{u}} {g : ZFSet.{u}} (h : valid g (ordinal θ)) : previous g (ordinal θ) = aux θ := by
  have dom (i) (hi : i < θ) := h.1 (ordinal i) (mem_ordinal.2 ⟨i,hi,rfl⟩)
  apply previous_eq dom
  intro i hi p hp eq
  induction i using WellFoundedLT.induction generalizing p with
  | ind i ih =>
    rw [h.2 p hp (eq.symm ▸ mem_ordinal.2 ⟨i,hi,rfl⟩),eq]
    exact previous_eq (fun j hj => dom j (hj.trans hi)) (fun j hj => ih j hj (hj.trans hi))

def graph (θ : Ordinal.{u}) := ZFSet.range (fun i : Iio θ => ZFSet.pair (ordinal i.1) (aux i.1))

theorem valid_graph (θ : Ordinal.{u}) : valid (graph θ) (ordinal θ) := by
  have dom {i} (lt : i < θ) : ZFSet.pair (ordinal i) (aux i) ∈ graph θ := ZFSet.mem_range.2 ⟨⟨i,lt⟩,rfl⟩
  constructor
  · intro t ht
    obtain ⟨i,lt,rfl⟩ := mem_ordinal.1 ht
    exact ⟨_,dom lt,part_pair false _ _⟩
  · intro p hp _
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hp
    simp only [part_pair]
    apply Eq.symm
    refine previous_eq (fun j lt => ⟨_,dom (lt.trans i.2),part_pair false _ _⟩) ?_
    intro j _ p hp he
    obtain ⟨k,rfl⟩ := ZFSet.mem_range.1 hp
    rw [part_pair] at he ⊢
    exact congrArg aux (show k.1 = j by simpa only [Constructible.rank_ordinal] using congrArg ZFSet.rank (show ordinal k.1 = ordinal j from he))

private def prev {ι : Type} (g a : Term ι) : Term ι := previousTerm.substitute ![g,a]

private theorem eval_prev {ι : Type} (g a : Term ι) (ρ : ι → ZFSet.{u}) :
    (prev g a).eval ρ = previous (g.eval ρ) (a.eval ρ) := by
  refine (eval_substitute _ _ _).trans (congrArg previousTerm.eval ?_)
  funext i; fin_cases i <;> rfl

/-- The matrix asserting that g computes S at a with value y is bounded. -/
theorem bounded_history : Bounded (fun v : Fin 3 → ZFSet.{u} => valid (v 0) (v 1) ∧ v 2 = previous (v 0) (v 1)) := by
  have hdom : Bounded (fun v : Fin 3 → ZFSet.{u} => ∀ i ∈ v 1, ∃ p ∈ v 0, part false p = i) := by
    have base := simple_eq ((field false (Term.var (none : Option (Option (Fin 3))))).simple)
      (simple_var (some none))
    apply (Bounded.all 1 ((simple_var (some (0 : Fin 3))).exists_mem id (base))).congr
    intro v
    exact forall_congr' fun i => imp_congr_right fun _ => exists_congr fun p => and_congr_right fun _ => by
      rw [eval_field]; rfl
  let lhs := field false (Term.var (none : Option (Fin 3)))
  let rhs := field true (Term.var (none : Option (Fin 3)))
  have first := simple_mem lhs.simple (simple_var (some 1))
  have second := simple_eq rhs.simple ((prev (.var (some 0)) lhs).simple)
  have hstep := Bounded.all (0 : Fin 3) (first.imp second)
  have result := simple_eq (simple_var (2 : Fin 3)) ((prev (.var 0) (.var 1)).simple)
  apply ((hdom.conj hstep).conj result).congr
  intro v
  simp only [lhs,rhs,eval_field,eval_prev,Term.eval,env,Option.elim_none,Option.elim_some]
  rfl

/-- A single unbounded existential quantifier over a Δ₀ formula defines S. -/
def formula {ι : Type} (a y : ι) : Fml ι := exSets fun i g =>
  bounded_history.{u}.choose.formula ![g,i a,i y]

theorem realize_formula {W : Set ZFSet.{u}} (hw : Transitive W) {ι : Type} (ρ : ι → W) (a y : ι) :
    (formula.{u} a y).Realize ρ ↔ ∃ g ∈ W, valid g (ρ a).1 ∧ (ρ y).1 = previous g (ρ a).1 := by
  simp only [formula,realize_exSets,Delta.absolute hw]
  apply Iff.trans (exists_congr fun z : W => bounded_history.choose_spec _)
  exact ⟨fun ⟨z,h⟩ => ⟨z.1,z.2,h⟩,fun ⟨z,hz,h⟩ => ⟨⟨z,hz⟩,h⟩⟩

theorem eq_aux_of_realize {W : Set ZFSet.{u}} (hw : Transitive W) {ι : Type} (ρ : ι → W) {a y : ι} {θ : Ordinal.{u}}
    (ha : (ρ a).1 = ordinal θ) (h : (formula.{u} a y).Realize ρ) : (ρ y).1 = aux θ := by
  obtain ⟨g,_,hv,e⟩ := (realize_formula hw ρ _ _).1 h
  rw [ha] at hv e
  exact e.trans (eq_aux_of_valid hv)

theorem realize_of_graph {W : Set ZFSet.{u}} (hw : Transitive W) {ι : Type} (ρ : ι → W) {a y : ι} {θ : Ordinal.{u}}
    (ha : (ρ a).1 = ordinal θ) (hg : graph θ ∈ W) (hy : (ρ y).1 = aux θ) : (formula.{u} a y).Realize ρ := by
  apply (realize_formula hw ρ _ _).2
  rw [ha,hy]
  exact ⟨_,hg,valid_graph _,(eq_aux_of_valid (valid_graph _)).symm⟩

end Auxiliary
end
end Square.Jensen
