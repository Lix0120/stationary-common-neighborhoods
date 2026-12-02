import StationaryPH.Square.Constructible

namespace Square.Jensen
open Set
universe u
noncomputable section

/-- Jensen's five schemata for the rudimentary functions (Jensen, §1). -/
inductive Rud : ℕ → Type
  | proj {n} (i : Fin n) : Rud n
  | diff {n} (i j : Fin n) : Rud n
  | pair {n} (i j : Fin n) : Rud n
  | comp {m n} (g : Rud m) (h : Fin m → Rud n) : Rud n
  | union {n} (g : Rud (n+1)) : Rud (n+1)

/-- In the union schema, the first variable bounds the union. -/
def Rud.eval : {n : ℕ} → Rud n → (Fin n → ZFSet.{u}) → ZFSet.{u}
  | _, .proj i, x => x i
  | _, .diff i j, x => x i \ x j
  | _, .pair i j, x => {x i,x j}
  | _, .comp g h, x => g.eval (fun k => (h k).eval x)
  | _, .union g, x => ZFSet.sUnion (ZFSet.range fun z : (x 0).toSet => g.eval (Fin.cons z.1 (Fin.tail x)))

def Closed (A : Set ZFSet.{u}) : Prop :=
  ∀ {n} (g : Rud n) (x : Fin n → ZFSet.{u}), (∀ i, x i ∈ A) → g.eval x ∈ A

private def step (a : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun p : Σ n : ℕ, Rud n × (Fin n → a.toSet) => p.2.1.eval (fun k => (p.2.2 k).1)

private theorem mem_step {a z : ZFSet.{u}} : z ∈ step a ↔
    ∃ n, ∃ g : Rud n, ∃ x : Fin n → a.toSet, g.eval (fun k => (x k).1) = z := by
  rw [step,ZFSet.mem_range]
  exact ⟨fun ⟨⟨n,g,x⟩,he⟩ => ⟨n,g,x,he⟩,fun ⟨n,g,x,he⟩ => ⟨⟨n,g,x⟩,he⟩⟩

private def iter (a : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => a
  | n+1 => step (iter a n)

/-- The rudimentary closure of a set A. -/
def closure (a : ZFSet.{u}) : ZFSet.{u} := ZFSet.sUnion (ZFSet.range (iter a))

private theorem mem_closure {a z : ZFSet.{u}} : z ∈ closure a ↔ ∃ n, z ∈ iter a n := by
  rw [closure,ZFSet.mem_sUnion]
  simp only [ZFSet.mem_range]
  exact ⟨fun ⟨_,⟨n,rfl⟩,hx⟩ => ⟨n,hx⟩,fun ⟨n,hx⟩ => ⟨_,⟨n,rfl⟩,hx⟩⟩

theorem subset_closure (a : ZFSet.{u}) : a ⊆ closure a := fun _ h => mem_closure.2 ⟨0,h⟩

private theorem iter_mono (a : ZFSet.{u}) : Monotone (fun n => (iter a n).toSet) := by
  apply monotone_nat_of_le_succ
  intro n z hz
  exact mem_step.2 ⟨1,Rud.proj 0,fun _ => ⟨z,hz⟩,rfl⟩

theorem closure_closed (a : ZFSet.{u}) : Closed (closure a).toSet := by
  intro n g x hx
  choose j hj using fun i => mem_closure.1 (hx i)
  let k := Finset.univ.sup j
  exact mem_closure.2 ⟨k+1,mem_step.2 ⟨n,g,
    fun i => ⟨x i,iter_mono a (Finset.le_sup (f := j) (Finset.mem_univ i)) (hj i)⟩,rfl⟩⟩

theorem closure_least {a : ZFSet.{u}} {A : Set ZFSet.{u}} (hA : Closed A) (ha : a.toSet ⊆ A) :
    (closure a).toSet ⊆ A := by
  intro x hx
  obtain ⟨n,hn⟩ := mem_closure.1 hx
  clear hx
  induction n generalizing x with
  | zero => exact ha hn
  | succ n ih =>
    obtain ⟨m,g,v,rfl⟩ := mem_step.1 hn
    exact hA g _ fun i => ih (v i).2

/-- x and every set in its transitive closure are in A. -/
private def hereditary (A : Set ZFSet.{u}) (x : ZFSet.{u}) : Prop :=
  A x ∧ ∀ y : x.toSet, hereditary A y.1
termination_by x.rank
decreasing_by exact ZFSet.rank_lt_of_mem y.2

private theorem hereditary_iff (A : Set ZFSet.{u}) (x : ZFSet.{u}) :
    hereditary A x ↔ x ∈ A ∧ ∀ y ∈ x, hereditary A y := by
  rw [hereditary]
  exact and_congr_right' ⟨fun h y hy => h ⟨y,hy⟩,fun h y => h y.1 y.2⟩

private theorem hereditary_closed {A : Set ZFSet.{u}} (hA : Closed A) : Closed (hereditary A) := by
  intro n g v hv
  have inA {m} {p : Fin m → ZFSet.{u}} (hp : ∀ i, hereditary A (p i)) (f : Rud m) :
      f.eval p ∈ A := hA f p (fun i => ((hereditary_iff _ _).1 (hp i)).1)
  induction g with
  | proj i => exact hv i
  | diff i j =>
    refine (hereditary_iff _ _).2 ⟨inA hv (.diff i j),?_⟩
    intro y hy
    exact ((hereditary_iff _ _).1 (hv i)).2 _ (ZFSet.mem_diff.1 hy).1
  | pair i j =>
    refine (hereditary_iff _ _).2 ⟨inA hv (.pair i j),?_⟩
    intro y hy
    obtain h | h := ZFSet.mem_pair.1 hy
    · exact h ▸ hv i
    · exact h ▸ hv j
  | comp g h ihg ih => exact ihg _ (fun i => ih i v hv)
  | union g ih =>
    refine (hereditary_iff _ _).2 ⟨inA hv (.union g),?_⟩
    intro y hy
    obtain ⟨s,hs,hy⟩ := ZFSet.mem_sUnion.1 hy
    obtain ⟨z,rfl⟩ := ZFSet.mem_range.1 hs
    have h := ih (Fin.cons z.1 (Fin.tail v)) (Fin.forall_fin_succ.2 ⟨
      ((hereditary_iff _ _).1 (hv 0)).2 _ z.2,fun i => hv i.succ⟩)
    exact ((hereditary_iff _ _).1 h).2 _ hy

/-- Jensen, Lemma 1.5. The rudimentary closure of a transitive set is transitive. -/
theorem closure_transitive {a : ZFSet.{u}} (ha : a.IsTransitive) : (closure a).IsTransitive := by
  let A := (closure a).toSet
  have hh : a.toSet ⊆ hereditary A := by
    intro x hx
    induction x using ZFSet.inductionOn with
    | _ x ih =>
      exact (hereditary_iff _ _).2 ⟨subset_closure a hx,fun y hy => ih y hy (ha _ hx hy)⟩
  intro x hx y hy
  have h := closure_least (hereditary_closed (closure_closed a)) hh hx
  exact ((hereditary_iff _ _).1 (((hereditary_iff _ _).1 h).2 y hy)).1

/-- rud(a) is the rudimentary closure of a ∪ {a}. -/
def rud (a : ZFSet.{u}) : ZFSet.{u} := closure (insert a a)

theorem rud_transitive {a : ZFSet.{u}} (ha : a.IsTransitive) : (rud a).IsTransitive := by
  apply closure_transitive
  intro x hx y hy
  apply ZFSet.mem_insert_iff.2
  rcases ZFSet.mem_insert_iff.1 hx with rfl | hin
  · exact Or.inr hy
  · exact Or.inr (ha x hin hy)

/-- Jensen's hierarchy. -/
def level (α : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sUnion (ZFSet.range fun β : Iio α => rud (level β.1))
termination_by α
decreasing_by exact β.2

theorem mem_level {x : ZFSet.{u}} {α : Ordinal.{u}} :
    x ∈ level α ↔ ∃ β < α, x ∈ rud (level β) := by
  rw [level,ZFSet.mem_sUnion]
  simp only [ZFSet.mem_range]
  exact ⟨fun ⟨_,⟨⟨β,hβ⟩,rfl⟩,hx⟩ => ⟨β,hβ,hx⟩,fun ⟨β,hβ,hx⟩ => ⟨_,⟨⟨β,hβ⟩,rfl⟩,hx⟩⟩

theorem level_mono {α β : Ordinal.{u}} (h : α ≤ β) : level α ⊆ level β := by
  intro x hx
  obtain ⟨γ,hγ,hy⟩ := mem_level.1 hx
  exact mem_level.2 ⟨γ,hγ.trans_le h,hy⟩

theorem level_transitive (α : Ordinal.{u}) : (level α).IsTransitive := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro y hy x hx
    obtain ⟨β,hβ,hb⟩ := mem_level.1 hy
    exact mem_level.2 ⟨β,hβ,rud_transitive (ih β hβ) _ hb hx⟩

@[simp] theorem level_zero : level (0 : Ordinal.{u}) = ∅ := by ext x; simp [mem_level]

@[simp] theorem level_succ (α : Ordinal.{u}) : level (Order.succ α) = rud (level α) := by
  apply ZFSet.ext; intro x
  refine ⟨?_,fun h => mem_level.2 ⟨α,Order.lt_succ _,h⟩⟩
  intro h
  obtain ⟨β,hβ,hDef⟩ := mem_level.1 h
  rcases (Order.lt_succ_iff.1 hβ).lt_or_eq with hlt | rfl
  · exact subset_closure _ (ZFSet.mem_insert_iff.2 (Or.inr (mem_level.2 ⟨β,hlt,hDef⟩)))
  · exact hDef

end
end Square.Jensen
