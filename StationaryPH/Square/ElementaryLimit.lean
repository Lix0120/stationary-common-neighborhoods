import Mathlib.ModelTheory.DirectLimit
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.Order.WellFounded
import Mathlib.Tactic.FinCases

namespace Square.ElementaryLimit
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Set
universe u v w v₁ v₂
variable {L : Language.{v₁,v₂}} {I : Type v} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
variable {M : I → Type w} [∀ i, L.Structure (M i)]
variable (f : ∀ i j, i ≤ j → M i ↪ₑ[L] M j)
abbrev embeddings (i j : I) (h : i ≤ j) := (f i j h).toEmbedding
local notation "F" => embeddings f
variable [DirectedSystem M (fun i j h => embeddings f i j h)]
local notation "D" => Language.DirectLimit M F
local notation "incl" => DirectLimit.of L I M F

/-- The stage embeddings into the direct limit of elementary embeddings are elementary. -/
theorem realize {α : Type u} {n : ℕ} (φ : L.BoundedFormula α n)
    (i : I) (v : α → M i) (xs : Fin n → M i) :
    φ.Realize (incl i ∘ v) (incl i ∘ xs) ↔ φ.Realize v xs := by
  induction φ generalizing i with
  | falsum => rfl
  | equal t s =>
    simp only [BoundedFormula.Realize,← Sum.comp_elim,HomClass.realize_term]
    exact (incl i).injective.eq_iff
  | rel R ts =>
    simp only [BoundedFormula.Realize,← Sum.comp_elim,HomClass.realize_term]
    exact (incl i).map_rel R _
  | imp φ ψ hφ hψ => exact imp_congr (hφ _ _ _) (hψ _ _ _)
  | all φ ih =>
    simp only [BoundedFormula.realize_all]
    constructor
    · intro h a
      apply (ih i v (Fin.snoc xs a)).1
      rw [Fin.comp_snoc]
      exact h _
    · intro h a
      obtain ⟨j,y,rfl⟩ := DirectLimit.exists_of a
      obtain ⟨k,hik,hjk⟩ := directed_of (· ≤ ·) i j
      let g := f i k hik
      let z := f j k hjk y
      have h' := (g.map_boundedFormula φ.all v xs).2 h
      obtain H := (ih k (g ∘ v) (Fin.snoc (g ∘ xs) z)).2 (h' z)
      have eq (x : M i) : incl k (g x) = incl i x := DirectLimit.of_f (hij := hik)
      have ey : incl k z = incl j y := DirectLimit.of_f (hij := hjk)
      rw [Fin.comp_snoc] at H
      simpa only [Function.comp_def,eq,ey] using H

/-- The elementary embedding of a stage into the direct limit. -/
def of (i : I) : M i ↪ₑ[L] D where
  toFun := incl i
  map_formula' := fun {_} φ v => by
    simpa only [Formula.Realize,Unique.eq_default ((incl i) ∘ (default : Fin 0 → M i))] using
      realize f φ i v default

/-- Every countable family is in the image of one stage when every countable sequence
of indices has an upper bound. -/
theorem lift_sequence (upper : ∀ s : ℕ → I, ∃ i, ∀ n, s n ≤ i) (s : ℕ → D) :
    ∃ i, ∃ t : ℕ → M i, ∀ n, incl i (t n) = s n := by
  choose j y hy using fun n => DirectLimit.exists_of (s n)
  obtain ⟨i,hi⟩ := upper j
  exact ⟨i,fun n => f _ _ (hi n) (y n),fun n => (DirectLimit.of_f (hij := hi n)).trans (hy n)⟩

/-- A binary relation well founded at each stage is well founded in a countably
directed limit (Shelah–Stanley, Proposition 6.1). -/
theorem wellFounded (upper : ∀ s : ℕ → I, ∃ i, ∀ n, s n ≤ i) (R : L.Relations 2)
    (wf : ∀ i, WellFounded fun x y : M i => RelMap R ![x,y]) :
    WellFounded fun x y : D => RelMap R ![x,y] := by
  rw [WellFounded.wellFounded_iff_no_descending_seq]
  refine ⟨?_⟩
  rintro ⟨s,hs⟩
  obtain ⟨i,t,ht⟩ := lift_sequence f upper s
  refine (WellFounded.wellFounded_iff_no_descending_seq.1 (wf i)).false ⟨t,fun n => ?_⟩
  apply (Embedding.map_rel (incl i) R ![t (n+1),t n]).1
  have eq : incl i ∘ ![t (n+1),t n] = ![s (n+1),s n] := by
    funext x
    fin_cases x <;> simp [ht]
  rw [eq]
  exact hs n

end Square.ElementaryLimit
