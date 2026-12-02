import StationaryPH.Threading.Extension
import Mathlib.Data.Set.Finite.Lattice

namespace Threading

open Set
universe u v
variable {K : Type u} [LinearOrder K] {A : Type v} [AddCommGroup A]

/-- A coherent sequence of rows has a common extension modulo finite sets. At coordinate ξ,
choose the row with the least index whose domain contains ξ. -/
theorem countable_rows (a : ℕ → K) (ha : Monotone a) (η : K) (hη : ∀ n, a n ≤ η)
    (f : (n : ℕ) → Row (a n) A)
    (hf : ∀ m n (hmn : m ≤ n), rowClass (f m) = rowClass (res (ha hmn) (f n))) :
    ∃ g : Row η A, ∀ n, rowClass (res (hη n) g) = rowClass (f n) := by
  classical
  let g (ξ : Iio η) := if h : ∃ n, ξ.val < a n then f (Nat.find h) ⟨ξ.val,Nat.find_spec h⟩ else 0
  refine ⟨g,?_⟩
  intro n
  apply (rowClass_eq_iff _ _).mpr
  let inc (j : Fin (n+1)) (ξ : Iio (a j.val)) : Iio (a n) := ⟨ξ.val,ξ.prop.trans_le (ha (by omega))⟩
  let E (j : Fin (n+1)) := inc j '' {ξ | f j.val ξ ≠ res (ha (show j.val ≤ n by omega)) (f n) ξ}
  have hE (j : Fin (n+1)) : (E j).Finite := ((rowClass_eq_iff _ _).mp (hf j.val n (by omega))).image _
  apply (Set.finite_iUnion hE).subset
  intro ξ herr
  have hx : ∃ m, ξ.val < a m := ⟨n,ξ.prop⟩
  let j : Fin (n+1) := ⟨Nat.find hx, Nat.lt_succ_of_le (Nat.find_min' hx ξ.prop)⟩
  let xj : Iio (a j.val) := ⟨ξ.val,Nat.find_spec hx⟩
  refine mem_iUnion.mpr ⟨j,xj,?_,rfl⟩
  intro he
  apply herr
  change (if h : ∃ m, ξ.val < a m then f (Nat.find h) ⟨ξ.val,Nat.find_spec h⟩ else 0) = f n ξ
  rw [dif_pos hx]
  exact he

end Threading
