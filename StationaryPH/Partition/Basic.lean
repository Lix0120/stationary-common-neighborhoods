import Mathlib.Order.Directed

/-! Tuples, full flags, and the partition hypotheses of §6.1. -/

namespace Partition

universe u v w

/-- A nonempty tuple of length at most `r`. -/
@[ext] structure Tuple (P : Type u) (r : ℕ) where
  val : List P
  pos : 0 < val.length
  le : val.length ≤ r

def singleton {P : Type u} {n : ℕ} (p : P) : Tuple P (n + 1) :=
  ⟨[p], by simp, by simp⟩

def Tuple.map {P : Type u} {Q : Type v} {r : ℕ} (s : Tuple P r) (g : P → Q) :
    Tuple Q r := ⟨s.val.map g, by simpa using s.pos, by simpa using s.le⟩

/-- A full flag under deletion of coordinates. -/
structure Flag (P : Type u) (r : ℕ) where
  face : Fin r → Tuple P r
  length_eq : ∀ i, (face i).val.length = i.val + 1
  sub : ∀ i j, i ≤ j → (face i).val.Sublist (face j).val

def Flag.map {P : Type u} {Q : Type v} {r : ℕ} (f : Flag P r) (g : P → Q) : Flag Q r where
  face j := (f.face j).map g
  length_eq i := by simpa [Tuple.map] using f.length_eq i
  sub i j hij := (f.sub i j hij).map g

def Cofinal {P : Type u} [Preorder P] {n : ℕ} (F : Tuple P (n + 1) → P) : Prop :=
  (∀ p, p ≤ F (singleton p)) ∧
    ∀ s t : Tuple P (n + 1), s.val.Sublist t.val → F s ≤ F t

def PH (P : Type u) [Preorder P] (n : ℕ) (C : Type v) : Prop :=
  ∀ c : (Fin (n + 1) → P) → C, ∃ F : Tuple P (n + 1) → P, Cofinal F ∧
    ∃ i : C, ∀ f : Flag P (n + 1), c (fun j => F (f.face j)) = i

def TukeyLE (P : Type u) (Q : Type v) [Preorder P] [Preorder Q] : Prop :=
  ∃ g : P → Q, ∀ q : Q, ∃ b : P, ∀ p : P, g p ≤ q → p ≤ b

end Partition
