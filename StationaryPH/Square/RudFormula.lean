import StationaryPH.Square.RudTerms

namespace Square.Jensen
open Forcing Forcing.SetFormula FirstOrder

universe u
noncomputable section

namespace Term
variable {α : Type}

def empty (a : Term α) := diff a a
def one (a : Term α) := pair a.empty a.empty
def inter (a b : Term α) := diff a (diff a b)
def neg (a b : Term α) := diff a.one b
def testNonempty (a : Term α) := union a (a.one.map some)
def testMem (a b : Term α) := (inter (pair a a) b).testNonempty
def testEq (a b : Term α) := inter (neg a (diff a b).testNonempty) (neg a (diff b a).testNonempty)

@[simp] theorem eval_empty (a : Term α) (v : α → ZFSet.{u}) : a.empty.eval v = ∅ := by
  apply ZFSet.ext; intro z; simp [empty,eval,ZFSet.mem_diff]

@[simp] theorem eval_one (a : Term α) (v : α → ZFSet.{u}) : a.one.eval v = {∅} := by
  simp [one,eval,eval_empty]

@[simp] theorem mem_inter (a b : Term α) (v : α → ZFSet.{u}) (z : ZFSet.{u}) :
    z ∈ (a.inter b).eval v ↔ z ∈ a.eval v ∧ z ∈ b.eval v := by
  simp only [inter,eval,ZFSet.mem_diff]; tauto

@[simp] theorem mem_neg (a b : Term α) (v : α → ZFSet.{u}) :
    ∅ ∈ (a.neg b).eval v ↔ ∅ ∉ b.eval v := by simp [neg,eval,ZFSet.mem_diff]

@[simp] theorem mem_testNonempty (a : Term α) (v : α → ZFSet.{u}) :
    ∅ ∈ a.testNonempty.eval v ↔ ∃ z, z ∈ a.eval v := by
  simp [testNonempty,mem_eval_union,eval_map,eval_one]

@[simp] theorem mem_testMem (a b : Term α) (v : α → ZFSet.{u}) :
    ∅ ∈ (a.testMem b).eval v ↔ a.eval v ∈ b.eval v := by
  simp [testMem,mem_inter,eval,ZFSet.mem_pair]

@[simp] theorem mem_testEq (a b : Term α) (v : α → ZFSet.{u}) :
    ∅ ∈ (a.testEq b).eval v ↔ a.eval v = b.eval v := by
  simp only [testEq,mem_inter,mem_neg,mem_testNonempty,eval,ZFSet.mem_diff]
  exact ⟨fun ⟨h,k⟩ => ZFSet.ext fun z => ⟨fun hz => by_contra fun hn => h ⟨z,hz,hn⟩,
    fun hz => by_contra fun hn => k ⟨z,hz,hn⟩⟩,fun eq => by simp [eq]⟩

end Term

/-- Rudimentary evaluation of a membership formula over the set A. -/
def formula {α : Type} : {n : ℕ} → setLanguage.BoundedFormula α n → {β : Type} →
    Term β → (α → Term β) → (Fin n → Term β) → Term β
  | _, .falsum, _, a, _, _ => a.empty
  | _, .equal s t, _, _, v, x => (Sum.elim v x (varOf s)).testEq (Sum.elim v x (varOf t))
  | _, .rel .mem t, _, _, v, x => (Sum.elim v x (varOf (t 0))).testMem (Sum.elim v x (varOf (t 1)))
  | _, .imp φ ψ, _, a, v, x => a.neg ((formula φ a v x).diff (formula ψ a v x))
  | _, .all φ, _, a, v, x =>
    a.neg (.union a ((a.map some).neg (formula φ (a.map some) (fun i => (v i).map some)
      (Fin.snoc (fun i => (x i).map some) (.var none)))))

private theorem eval_var {α β : Type} {n : ℕ} {A : ZFSet.{u}}
    {v : α → Term β} {x : Fin n → Term β} {w : β → ZFSet.{u}} {p : α → A.toSet} {q : Fin n → A.toSet}
    (hv : ∀ i, (v i).eval w = (p i).1) (hx : ∀ j, (x j).eval w = (q j).1)
    (t : setLanguage.Term (α ⊕ Fin n)) :
      (Sum.elim v x (varOf t)).eval w = (t.realize (Sum.elim p q)).1 := by
    rw [realize_term]
    cases varOf t with
    | inl i => exact hv i
    | inr i => exact hx i

theorem eval_formula {α β : Type} {n : ℕ} (φ : setLanguage.BoundedFormula α n)
    (a : Term β) (v : α → Term β) (x : Fin n → Term β) (w : β → ZFSet.{u})
    {A : ZFSet.{u}} (ha : a.eval w = A) (p : α → A.toSet) (q : Fin n → A.toSet)
    (hv : ∀ i, (v i).eval w = (p i).1) (hx : ∀ j, (x j).eval w = (q j).1) :
    ∅ ∈ (formula φ a v x).eval w ↔ φ.Realize p q := by
  induction φ generalizing β with
  | falsum => simp [formula,FirstOrder.Language.BoundedFormula.Realize]
  | equal s t => simp [formula,eval_var hv hx,FirstOrder.Language.BoundedFormula.Realize,Subtype.ext_iff]
  | rel R t =>
    cases R
    rw [formula,Term.mem_testMem,eval_var hv hx,eval_var hv hx]
    rfl
  | imp φ ψ ihφ ihψ =>
    simp only [formula,Term.mem_neg,Term.eval,ZFSet.mem_diff]
    have e := ihφ a v x w ha q hv hx
    have d := ihψ a v x w ha q hv hx
    change ¬(_ ∧ ¬_) ↔ (_ → _)
    exact ⟨fun h hφ => d.1 (by_contra fun hn => h ⟨e.2 hφ,hn⟩),fun h ⟨hφ,hψ⟩ => hψ (d.2 (h (e.1 hφ)))⟩
  | all φ ih =>
    simp only [formula,Term.mem_neg,Term.mem_eval_union,Term.mem_neg,not_exists,not_and,
      not_not,Language.BoundedFormula.realize_all,ha]
    suffices H : ∀ z : A.toSet, ∅ ∈ (formula φ (a.map some) (fun i => (v i).map some)
        (Fin.snoc (fun i => (x i).map some) (.var none))).eval (fun i => i.elim z.1 w) ↔
        φ.Realize p (Fin.snoc q z) from
      ⟨fun h z => (H z).1 (h z.1 z.2),fun h z hz => (H ⟨z,hz⟩).2 (h ⟨z,hz⟩)⟩
    intro z
    refine ih _ _ _ _ ?_ (Fin.snoc q z) ?_ ?_
    · simpa only [Term.eval_map] using ha
    · intro i; simpa only [Term.eval_map] using hv i
    · intro i
      induction i using Fin.lastCases with
      | last => simp [Term.eval]
      | cast i => simpa [Term.eval_map] using hx i

/-- Every subset of A definable over A with parameters is in rud(A)
(Jensen, Corollary 1.7, forward direction). -/
theorem Def_subset_rud (A : ZFSet.{u}) : Constructible.Def A ⊆ rud A := by
  intro b hb
  obtain ⟨hb,n,φ,p,hp⟩ := Constructible.mem_Def.1 hb
  let a : Term (Fin (n+1)) := .var 0
  let eval₀ : Fin (n+1) → ZFSet.{u} := Fin.cons A (fun i => (p i).1)
  let v : (Unit ⊕ Fin n) → Term (Option (Fin (n+1))) :=
    Sum.elim (fun _ => .var none) (fun j => .var (some j.succ))
  let χ := formula φ (a.map some) v Fin.elim0
  let t : Term (Fin (n+1)) := .union a (.union (((a.map some).one).inter χ) (.pair (.var (some none)) (.var (some none))))
  have eq : t.eval eval₀ = b := by
    apply ZFSet.ext; intro z
    have hχ (y : A.toSet) : ∅ ∈ χ.eval (fun i => i.elim y.1 eval₀) ↔ y.1 ∈ b := by
      rw [hp y]
      exact eval_formula φ _ _ _ _ rfl _ Fin.elim0 (fun i => by cases i <;> rfl) (fun j => Fin.elim0 j)
    simp only [t,Term.mem_eval_union,Term.mem_inter,Term.eval_one,ZFSet.mem_singleton,
      Option.elim_some,Option.elim_none]
    simp only [Term.eval,ZFSet.mem_pair,or_self]
    change (∃ y ∈ A, ∃ s, (s = ∅ ∧ s ∈ χ.eval (fun i => i.elim y eval₀)) ∧ z = y) ↔ z ∈ b
    constructor
    · rintro ⟨y,hy,s,⟨hs,hsχ⟩,hz⟩
      subst s
      subst z
      exact (hχ ⟨y,hy⟩).1 hsχ
    · intro h
      exact ⟨z,hb h,∅,⟨rfl,(hχ ⟨z,hb h⟩).2 h⟩,rfl⟩
  have h := closure_closed (insert A A) (t.code id) eval₀ (fun i => by
    apply subset_closure
    induction i using Fin.cases with
    | zero => exact ZFSet.mem_insert _ _
    | succ j => exact ZFSet.mem_insert_iff.2 (Or.inr (p j).2))
  rw [Term.eval_code] at h
  exact eq ▸ h

end
end Square.Jensen
