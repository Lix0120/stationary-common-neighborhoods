import StationaryPH.Roos.Complex
import StationaryPH.Partition.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases

namespace Roos
open Set CategoryTheory Opposite Partition
open scoped DirectSum
universe u v

private def pair {P : Type u} (x y : P) : Tuple P 2 := ⟨[x,y],by simp,by simp⟩

private theorem edge_colors {P : Type u} [Preorder P] {c : (Fin 2 → P) → ℕ}
    {F : Tuple P 2 → P} {k : ℕ} (h : ∀ f : Flag P 2, c (fun j => F (f.face j)) = k)
    (x y z : P) (hz : z = x ∨ z = y) : c ![F (singleton z),F (pair x y)] = k := by
  let f : Flag P 2 := {
    face := ![singleton z,pair x y]
    length_eq := by intro i; fin_cases i <;> rfl
    sub := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact List.singleton_sublist.2 (by simpa [pair] using hz)
      · exact (by decide : ¬ (1 : Fin 2) ≤ 0) hij |>.elim
      · rfl }
  have eq : (fun j => F (f.face j)) = ![F (singleton z),F (pair x y)] := by
    funext j; fin_cases j <;> rfl
  exact eq ▸ h f

variable {P : ℕ → Type u} [∀ j, Preorder (P j)] (G : ∀ j, System.{u,v} (P j))
private abbrev Indices (P : ℕ → Type u) := (j : ℕ) → P j
local notation "D" => Indices P
local notation "S" => sumSystem P G

/-- Under PH₁ every Roos one-cocycle for a countable direct sum is cohomologous
to one whose values have support in a fixed finite set. -/
theorem bounded_support_of_ph (ph : PH D 1 ℕ) (f : cocycles S) :
    ∃ (k : ℕ) (a : (x : D) → Obj S x), ∀ e : Edge D, ∀ j > k,
      (f - coboundary S a).val e j = 0 := by
  classical
  let c (s : Fin 2 → D) := if h : s 0 ≤ s 1 then (f.1 ⟨s 0,s 1,h⟩).support.sup id else 0
  obtain ⟨F,hF,k,hcolor⟩ := ph c
  let b (x : D) := F (singleton x)
  let q (x y : D) := F (pair x y)
  have leq {z x y : D} (h : z = x ∨ z = y) : b z ≤ q x y :=
    hF.2 _ _ (List.singleton_sublist.2 (by simpa [pair] using h))
  have bound {z x y : D} (h : z = x ∨ z = y) (j : ℕ) (hj : k < j) :
      f.1 ⟨b z,q x y,leq h⟩ j = 0 := by
    have hc := edge_colors hcolor x y z h
    have eq : (f.1 ⟨b z,q x y,leq h⟩).support.sup id = k := by
      change (if h' : b z ≤ q x y then _ else 0) = k at hc
      simpa only [dif_pos (leq h)] using hc
    by_contra hn
    exact (not_le_of_gt hj) (eq ▸ (Finset.le_sup (f := id) (DFinsupp.mem_support_iff.2 hn)))
  let a (x : D) := f.1 ⟨x,b x,hF.1 x⟩
  refine ⟨k,a,?_⟩
  rintro ⟨x,y,h⟩ j hj
  let t := q x y
  have hx : b x ≤ t := leq (Or.inl rfl)
  have hy : b y ≤ t := leq (Or.inr rfl)
  have e₁ := congrArg (fun a : Obj S x => a j) (f.2 x (b x) t (hF.1 x) hx)
  have e₂ := congrArg (fun a : Obj S y => a j) (f.2 y (b y) t (hF.1 y) hy)
  have e₃ := congrArg (fun a : Obj S x => a j) (f.2 x y t h ((hF.1 y).trans hy))
  change f.1 ⟨x,t,_⟩ j = a x j + res (G j) _ (f.1 ⟨b x,t,hx⟩ j) at e₁
  change f.1 ⟨y,t,_⟩ j = a y j + res (G j) _ (f.1 ⟨b y,t,hy⟩ j) at e₂
  change f.1 ⟨x,t,_⟩ j = f.1 ⟨x,y,h⟩ j + res (G j) _ (f.1 ⟨y,t,_⟩ j) at e₃
  rw [bound (x := x) (y := y) (Or.inl rfl) j hj,map_zero,add_zero] at e₁
  rw [bound (x := x) (y := y) (Or.inr rfl) j hj,map_zero,add_zero] at e₂
  rw [e₁,e₂] at e₃
  change f.1 ⟨x,y,h⟩ j - (a x j - res (G j) (h j) (a y j)) = 0
  rw [e₃]; abel

end Roos
