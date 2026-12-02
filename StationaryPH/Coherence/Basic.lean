import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Module.Basic

/-! The n-families and their coboundaries in §6.3. -/

namespace Coherence

open Set
universe u v
variable {K : Type u} [LinearOrder K] {A : Type v} {n : ℕ}

/-- At coordinate ξ the vertices of an n-tuple are strictly above ξ. -/
abbrev Family (K : Type u) [LinearOrder K] (A : Type v) (n : ℕ) :=
  (ξ : K) → (Fin n ↪o Ioi ξ) → A

def face {J : Type*} [Preorder J] (s : Fin (n+1) ↪o J) (j : Fin (n+1)) : Fin n ↪o J :=
  j.succAboveOrderEmb.trans s

/-- The alternating sum on all faces, with the common coordinate ξ. -/
def d [AddCommGroup A] (Φ : Family K A n) : Family K A (n+1) :=
  fun ξ s => ∑ j : Fin (n+1), ((-1 : ℤ) ^ j.val) • Φ ξ (face s j)

/-- The coordinates in the domain of a row. For n = 0 every coordinate is in the domain. -/
abbrev Below (s : Fin n ↪o K) := {ξ : K // ∀ j, ξ < s j}

def above (s : Fin n ↪o K) (ξ : Below s) : Fin n ↪o Ioi ξ.val :=
  OrderEmbedding.ofStrictMono (fun j => ⟨s j, ξ.2 j⟩) (fun _ _ h => s.strictMono h)

def row (Φ : Family K A n) (s : Fin n ↪o K) (ξ : Below s) : A := Φ ξ.val (above s ξ)

def errors (Φ Ψ : Family K A n) (s : Fin n ↪o K) : Set (Below s) :=
  {ξ | row Φ s ξ ≠ row Ψ s ξ}

def ModFinite (Φ Ψ : Family K A n) : Prop := ∀ s, (errors Φ Ψ s).Finite

def BoundedErrors (N : ℕ) (Φ Ψ : Family K A n) : Prop :=
  ∀ s, (errors Φ Ψ s).encard ≤ N

theorem BoundedErrors.modFinite {N : ℕ} {Φ Ψ : Family K A n}
    (h : BoundedErrors N Φ Ψ) : ModFinite Φ Ψ :=
  fun s => finite_of_encard_le_coe (h s)

end Coherence
