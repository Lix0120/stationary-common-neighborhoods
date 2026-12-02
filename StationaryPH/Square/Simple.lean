import StationaryPH.Square.RudFormula

namespace Square.Jensen
open Set
universe u
noncomputable section

/-- Formulas with membership, negation, conjunction, and bounded universal quantifiers. -/
inductive Delta : Type → Type 1
  | mem {α} (i j : α) : Delta α
  | neg {α} (φ : Delta α) : Delta α
  | conj {α} (φ ψ : Delta α) : Delta α
  | all {α} (i : α) (φ : Delta (Option α)) : Delta α

abbrev env {α : Type} (v : α → ZFSet.{u}) (x : ZFSet.{u}) : Option α → ZFSet.{u} := fun i => i.elim x v

def Delta.eval {α : Type} : Delta α → (α → ZFSet.{u}) → Prop
  | .mem i j,v => v i ∈ v j
  | .neg φ,v => ¬ φ.eval v
  | .conj φ ψ,v => φ.eval v ∧ ψ.eval v
  | .all i φ,v => ∀ z ∈ v i, φ.eval (env v z)

def Delta.map {α β : Type} (r : α → β) : Delta α → Delta β
  | .mem i j => .mem (r i) (r j)
  | .neg φ => .neg (φ.map r)
  | .conj φ ψ => .conj (φ.map r) (ψ.map r)
  | .all i φ => .all (r i) (φ.map (Option.map r))

theorem env_comp_map {α β : Type} (r : α → β) (v : β → ZFSet.{u}) (z : ZFSet.{u}) :
    env v z ∘ Option.map r = env (v ∘ r) z := by funext i; cases i <;> rfl

theorem Delta.eval_map {α β : Type} (r : α → β) (φ : Delta α) (v : β → ZFSet.{u}) :
    (φ.map r).eval v ↔ φ.eval (v ∘ r) := by
  induction φ generalizing β with
  | mem => rfl
  | neg φ ih => exact not_congr (ih _ _)
  | conj φ ψ ih jh => exact and_congr (ih _ _) (jh _ _)
  | all i φ ih => simp only [Delta.map,Delta.eval,ih,env_comp_map,Function.comp_apply]

abbrev Bounded {α : Type} (P : (α → ZFSet.{u}) → Prop) :=
  ∃ φ : Delta α, ∀ v, φ.eval v ↔ P v

theorem Bounded.congr {α : Type} {P Q : (α → ZFSet.{u}) → Prop} (h : Bounded P)
    (eq : ∀ v, P v ↔ Q v) : Bounded Q :=
  ⟨h.choose,fun v => (h.choose_spec v).trans (eq v)⟩

theorem Bounded.neg {α : Type} {P : (α → ZFSet.{u}) → Prop} (h : Bounded P) : Bounded (fun v => ¬ P v) :=
  ⟨.neg h.choose,fun v => not_congr (h.choose_spec v)⟩

theorem Bounded.conj {α : Type} {P Q : (α → ZFSet.{u}) → Prop} (h : Bounded P) (k : Bounded Q) :
    Bounded (fun v => P v ∧ Q v) := ⟨.conj h.choose k.choose,fun v => and_congr (h.choose_spec v) (k.choose_spec v)⟩

theorem Bounded.imp {α : Type} {P Q : (α → ZFSet.{u}) → Prop} (h : Bounded P) (k : Bounded Q) :
    Bounded (fun v => P v → Q v) := (h.conj k.neg).neg.congr fun _ => by tauto

theorem Bounded.all {α : Type} (i : α) {P : (Option α → ZFSet.{u}) → Prop} (h : Bounded P) :
    Bounded (fun v => ∀ z ∈ v i, P (env v z)) :=
  ⟨.all i h.choose,fun _ => forall_congr' fun _ => forall_congr' fun _ => h.choose_spec _⟩

theorem Bounded.map {α β : Type} {P : (α → ZFSet.{u}) → Prop} (h : Bounded P) (r : α → β) :
    Bounded (fun v => P (v ∘ r)) :=
  ⟨h.choose.map r,fun _ => (Delta.eval_map _ _ _).trans (h.choose_spec _)⟩

/-- Jensen's two criteria for simplicity, allowing any reindexing of the parameters. -/
structure Simple {α : Type} (f : (α → ZFSet.{u}) → ZFSet.{u}) : Prop where
  mem {β : Type} (r : α → β) (i : β) : Bounded (fun v => v i ∈ f (v ∘ r))
  all {β : Type} (r : α → β) {P : (Option β → ZFSet.{u}) → Prop} (h : Bounded P) :
    Bounded (fun v => ∀ z ∈ f (v ∘ r), P (env v z))

theorem Simple.map {α β : Type} {f : (α → ZFSet.{u}) → ZFSet.{u}} (h : Simple f) (r : α → β) :
    Simple (fun v => f (v ∘ r)) where
  mem s i := h.mem (s ∘ r) i
  all s _ p := h.all (s ∘ r) p

theorem simple_var {α : Type} (i : α) : Simple (fun v : α → ZFSet.{u} => v i) where
  mem r j := ⟨.mem j (r i),fun _ => Iff.rfl⟩
  all r _ p := p.all (r i)

theorem Simple.exists_mem {α β : Type} {f : (α → ZFSet.{u}) → ZFSet.{u}} (h : Simple f) (r : α → β)
    {P : (Option β → ZFSet.{u}) → Prop} (p : Bounded P) : Bounded (fun v => ∃ z ∈ f (v ∘ r), P (env v z)) :=
  (h.all r p.neg).neg.congr fun _ => by simp

theorem simple_subset {α : Type} {f g : (α → ZFSet.{u}) → ZFSet.{u}} (hf : Simple f) (hg : Simple g) :
    Bounded (fun v => f v ⊆ g v) := hf.all id (hg.mem some none)

theorem simple_eq {α : Type} {f g : (α → ZFSet.{u}) → ZFSet.{u}} (hf : Simple f) (hg : Simple g) :
    Bounded (fun v => f v = g v) :=
  ((simple_subset hf hg).conj (simple_subset hg hf)).congr fun _ =>
    ⟨fun ⟨h,k⟩ => ZFSet.ext fun _ => ⟨fun hz => h hz,fun hz => k hz⟩,fun eq => eq ▸ ⟨fun _ h => h,fun _ h => h⟩⟩

theorem simple_mem {α : Type} {f g : (α → ZFSet.{u}) → ZFSet.{u}} (hf : Simple f) (hg : Simple g) :
    Bounded (fun v => f v ∈ g v) :=
  (hg.exists_mem id (simple_eq (simple_var none) (hf.map some))).congr fun _ =>
    ⟨fun ⟨_,hz,he⟩ => he ▸ hz,fun hz => ⟨_,hz,rfl⟩⟩

/-- Substitution of simple functions in a bounded formula. -/
theorem bounded_subst {α β : Type} (φ : Delta α) (g : α → (β → ZFSet.{u}) → ZFSet.{u})
    (hg : ∀ i, Simple (g i)) : Bounded (fun v => φ.eval (fun i => g i v)) := by
  induction φ generalizing β with
  | mem i j => exact simple_mem (hg i) (hg j)
  | neg φ ih => exact (ih g hg).neg
  | conj φ ψ ih jh => exact (ih g hg).conj (jh g hg)
  | all i φ ih =>
    let k : Option _ → (Option β → ZFSet.{u}) → ZFSet.{u} :=
      fun t => t.elim (fun w => w none) (fun j w => g j (w ∘ some))
    have hk (t) : Simple (k t) := by cases t with
      | none => exact simple_var none
      | some j => exact (hg j).map some
    refine ((hg i).all id (ih k hk)).congr fun v => forall_congr' fun z => forall_congr' fun _ => ?_
    have eq : (fun j => k j (env v z)) = env (fun j => g j v) z := by
      funext j; cases j <;> rfl
    rw [eq]

theorem Bounded.subst {α β : Type} {P : (α → ZFSet.{u}) → Prop} (p : Bounded P)
    (g : α → (β → ZFSet.{u}) → ZFSet.{u}) (hg : ∀ i, Simple (g i)) :
    Bounded (fun v => P (fun i => g i v)) :=
  (bounded_subst p.choose g hg).congr fun _ => p.choose_spec _

end
end Square.Jensen
