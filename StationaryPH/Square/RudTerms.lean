import StationaryPH.Square.Rudimentary

namespace Square.Jensen
open Set
universe u
noncomputable section

/-- Terms for the rudimentary schemata with free variables in α and one bound variable
in a bounded union. -/
inductive Term : Type → Type 1
  | var {α} (i : α) : Term α
  | diff {α} (s t : Term α) : Term α
  | pair {α} (s t : Term α) : Term α
  | union {α} (a : Term α) (b : Term (Option α)) : Term α

namespace Term

def eval {α : Type} : Term α → (α → ZFSet.{u}) → ZFSet.{u}
  | .var i, v => v i
  | .diff a b, v => a.eval v \ b.eval v
  | .pair a b, v => {a.eval v,b.eval v}
  | .union a b, v => ZFSet.sUnion (ZFSet.range fun z : (a.eval v).toSet => b.eval (fun i => i.elim z.1 v))

@[simp] theorem mem_eval_union {α} (a : Term α) (b : Term (Option α)) (v : α → ZFSet.{u}) (y : ZFSet.{u}) :
    y ∈ (union a b).eval v ↔ ∃ z ∈ a.eval v, y ∈ b.eval (fun i => i.elim z v) := by
  rw [eval,ZFSet.mem_sUnion]
  simp only [ZFSet.mem_range]
  exact ⟨fun ⟨_,⟨z,rfl⟩,h⟩ => ⟨z.1,z.2,h⟩,fun ⟨z,hz,h⟩ => ⟨_,⟨⟨z,hz⟩,rfl⟩,h⟩⟩

protected def map {α β : Type} (f : α → β) : Term α → Term β
  | .var i => .var (f i)
  | .diff a b => .diff (a.map f) (b.map f)
  | .pair a b => .pair (a.map f) (b.map f)
  | .union a b => .union (a.map f) (b.map (Option.map f))

theorem eval_map {α β : Type} (f : α → β) (a : Term α) (v : β → ZFSet.{u}) :
    (a.map f).eval v = a.eval (v ∘ f) := by
  induction a generalizing β with
  | var i => rfl
  | diff a b ha hb => simp only [Term.map,eval,ha,hb]
  | pair a b ha hb => simp only [Term.map,eval,ha,hb]
  | union a b ha hb =>
    apply ZFSet.ext; intro y
    simp only [Term.map,mem_eval_union,ha,hb]
    refine exists_congr fun z => and_congr_right' ?_
    have eq : (fun i : Option β => i.elim z v) ∘ Option.map f =
        fun i : Option _ => i.elim z (v ∘ f) := by funext i; cases i <;> rfl
    rw [eq]

/-- Expression of a term in Jensen's five rudimentary schemata. -/
def code {α : Type} {n : ℕ} (r : α → Fin n) : Term α → Rud n
  | .var i => .proj (r i)
  | .diff a b => .comp (.diff (0 : Fin 2) 1) ![a.code r,b.code r]
  | .pair a b => .comp (.pair (0 : Fin 2) 1) ![a.code r,b.code r]
  | .union a b => .comp (.union (b.code (fun i => i.elim 0 (fun j => (r j).succ))))
      (Fin.cons (a.code r) (fun j => Rud.proj j))

theorem eval_code {α : Type} {n} (r : α → Fin n) (a : Term α) (v : Fin n → ZFSet.{u}) :
    (a.code r).eval v = a.eval (v ∘ r) := by
  induction a generalizing n with
  | var i => rfl
  | diff a b ha hb => exact congrArg₂ (· \ ·) (ha _ _) (hb _ _)
  | pair a b ha hb => exact congrArg₂ (fun x y : ZFSet.{u} => ({x,y} : ZFSet.{u})) (ha _ _) (hb _ _)
  | union a b ha hb =>
    apply ZFSet.ext; intro y
    rw [mem_eval_union]
    change y ∈ ZFSet.sUnion (ZFSet.range (fun z : ((a.code r).eval v).toSet =>
      (b.code (fun i => i.elim 0 (fun j => (r j).succ))).eval (Fin.cons z.1 v))) ↔ _
    rw [ZFSet.mem_sUnion]
    simp only [ZFSet.mem_range,hb]
    have eq (z : ZFSet.{u}) : (Fin.cons z v ∘ fun i : Option _ => i.elim 0 (fun j => (r j).succ)) =
        fun i : Option _ => i.elim z (v ∘ r) := by funext i; cases i <;> rfl
    simp only [eq]
    constructor
    · rintro ⟨_,⟨z,rfl⟩,hy⟩
      exact ⟨z.1,(ha _ _) ▸ z.2,hy⟩
    · rintro ⟨z,hz,hy⟩
      exact ⟨_,⟨⟨z,(ha _ _).symm ▸ hz⟩,rfl⟩,hy⟩

end Term
end
end Square.Jensen
