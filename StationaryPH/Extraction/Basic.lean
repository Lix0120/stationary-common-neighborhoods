import Mathlib.Data.Sym.Sym2
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! The ideal, the coloring of unordered pairs, and the definitions of §4. -/

namespace Extraction

open Set
open scoped Cardinal

universe u v
variable {α : Type u} {C : Type v}

/-- A proper ideal of subsets of `α`. -/
structure Ideal (α : Type u) where
  Null : Set α → Prop
  empty : Null ∅
  subset : ∀ {A B}, A ⊆ B → Null B → Null A
  union : ∀ {A B}, Null A → Null B → Null (A ∪ B)
  proper : ¬ Null univ

def Ideal.Pos (I : Ideal α) (A : Set α) := ¬ I.Null A

def Ideal.Uniform (I : Ideal α) (κ : Cardinal.{u}) :=
  ∀ A : Set α, #A < κ → I.Null A

def Ideal.Complete (I : Ideal α) (κ : Cardinal.{u}) :=
  ∀ (ι : Type u), #ι < κ → ∀ A : ι → Set α, (∀ j, I.Null (A j)) → I.Null (⋃ j, A j)

def Ideal.CountablyComplete (I : Ideal α) :=
  ∀ A : ℕ → Set α, (∀ n, I.Null (A n)) → I.Null (⋃ n, A n)

def Ideal.Normal [LT α] (I : Ideal α) :=
  ∀ A : α → Set α, (∀ ξ, I.Null (A ξ)) → I.Null {β | ∃ ξ < β, β ∈ A ξ}

/-- Density in the inclusion order and lower bounds for descending ω-sequences. -/
structure DenseFamily (I : Ideal α) (𝒟 : Set (Set α)) : Prop where
  pos : ∀ {A}, A ∈ 𝒟 → I.Pos A
  dense : ∀ {A}, I.Pos A → ∃ D ∈ 𝒟, D ⊆ A
  closed : ∀ D : ℕ → Set α, (∀ n, D n ∈ 𝒟) → (∀ n, D (n+1) ⊆ D n) →
    ∃ L ∈ 𝒟, ∀ n, L ⊆ D n

def Ideal.ClosedDense (I : Ideal α) := ∃ 𝒟, DenseFamily I 𝒟

/-- A coloring of the unordered pairs of distinct elements. -/
abbrev PairColoring (α : Type u) (C : Type v := by exact ℕ) := {p : Sym2 α // ¬ p.IsDiag} → C

def neighbors (c : PairColoring α C) (i : C) (x : α) : Set α :=
  {y | ∃ h : x ≠ y, c ⟨Sym2.mk (x,y), fun e => h (Sym2.mk_isDiag_iff.mp e)⟩ = i}

def gamma (c : PairColoring α C) (i : C) (X : Set α) (F : Finset α) : Set α :=
  {y | y ∈ X ∧ ∀ x ∈ F, y ∈ neighbors c i x}

@[simp] theorem gamma_empty (c : PairColoring α C) (i : C) (X : Set α) :
    gamma c i X ∅ = X := by ext; simp [gamma]

theorem gamma_insert [DecidableEq α] (c : PairColoring α C) (i : C) (X : Set α)
    (F : Finset α) (x : α) :
    gamma c i X (insert x F) = neighbors c i x ∩ gamma c i X F := by
  ext y
  simp [gamma, and_left_comm, and_comm, and_assoc]

def Freq (I : Ideal α) (c : PairColoring α C) (i : C) (A B : Set α) :=
  ∀ D : Set α, I.Pos D → D ⊆ B → I.Null {z | z ∈ A ∧ I.Null (neighbors c i z ∩ D)}

structure FrequentSeq (I : Ideal α) (c : PairColoring α C) (i : C) (B : ℕ → Set α) : Prop where
  pos : ∀ n, I.Pos (B n)
  freq : ∀ n m, n < m → Freq I c i (B n) (B m)

def Good (I : Ideal α) (c : PairColoring α C) (i : C) (B : ℕ → Set α) (F : Finset α) :=
  ∃ m₀ : ℕ, ∀ m ≥ m₀, I.Pos (gamma c i (B m) F)

noncomputable def exceptional (I : Ideal α) (c : PairColoring α C) (i : C)
    (B : ℕ → Set α) (F : Finset α) : Set α := by
  classical
  exact {z | z ∈ ⋃ n, B n ∧ Good I c i B F ∧ ¬ Good I c i B (insert z F)}

theorem neighbors_comm (c : PairColoring α C) (i : C) (x y : α) :
    y ∈ neighbors c i x ↔ x ∈ neighbors c i y := by
  have swap {x y : α} : y ∈ neighbors c i x → x ∈ neighbors c i y := by
    rintro ⟨h, hxy⟩
    refine ⟨h.symm, ?_⟩
    exact (congrArg c (Subtype.ext Sym2.eq_swap)).trans hxy
  exact ⟨swap, swap⟩

private def pairFinset [DecidableEq α] : Sym2 α → Finset α :=
  Sym2.lift ⟨fun x y => {x, y}, fun x y => Finset.pair_comm x y⟩

/-- Unordered pairs of distinct elements are the two-element subsets. -/
noncomputable def pairEquivFinset (α : Type u) :
    {p : Sym2 α // ¬ p.IsDiag} ≃ {F : Finset α // F.card = 2} := by
  classical
  have hcard (p : Sym2 α) : ¬ p.IsDiag → (pairFinset p).card = 2 := by
    induction p with
    | _ x y => exact fun h => Finset.card_pair (fun e => h (Sym2.mk_isDiag_iff.mpr e))
  let f (p : {p : Sym2 α // ¬ p.IsDiag}) : {F : Finset α // F.card = 2} :=
    ⟨pairFinset p.1, hcard p.1 p.2⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · have hmem (x : α) (p : Sym2 α) : x ∈ pairFinset p ↔ x ∈ p := by
      induction p with
      | _ y z => simp [pairFinset]
    intro a b hab
    apply Subtype.ext
    apply Sym2.ext
    intro x
    rw [← hmem x a.1, ← hmem x b.1]
    exact (congrArg (fun F : {F : Finset α // F.card = 2} => x ∈ F.1) hab).to_iff
  · rintro ⟨F, hF⟩
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hF
    exact ⟨⟨s(x, y), fun h => hxy (Sym2.mk_isDiag_iff.mp h)⟩, rfl⟩

@[simp] theorem pairEquivFinset_mk [DecidableEq α] (x y : α) (hxy : x ≠ y) :
    (pairEquivFinset α ⟨s(x, y), fun h => hxy (Sym2.mk_isDiag_iff.mp h)⟩).1 = {x, y} := by
  ext a
  simp [pairEquivFinset, pairFinset]

end Extraction
