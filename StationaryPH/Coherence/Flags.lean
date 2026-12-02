import StationaryPH.Coherence.Chains
import StationaryPH.Partition.Basic
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

namespace Coherence.Chains

open FreeAbelianGroup Partition
universe u
variable {K : Type u} {n N : ℕ}

/-- The index of a full flag is the sequence of deleted coordinates. -/
def FlagIndex : ℕ → Type
  | 0 => Unit
  | m+1 => Fin (m+1) × FlagIndex m

instance instFintypeFlagIndex : (m : ℕ) → Fintype (FlagIndex m)
  | 0 => inferInstanceAs (Fintype Unit)
  | m+1 =>
    letI := instFintypeFlagIndex m
    inferInstanceAs (Fintype (Fin (m+1) × FlagIndex m))

theorem card_flagIndex (n : ℕ) : Fintype.card (FlagIndex n) = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Fin (n+1) × FlagIndex n) = _
    simp [ih, Nat.factorial_succ]

def flagSign : {n : ℕ} → FlagIndex n → ℤ
  | 0, _ => 1
  | n+1, p => (-1)^p.1.val * (flagSign p.2 * (-1)^n)

theorem erase_sublist (s : Raw K (n+1)) (j : Fin (n+1)) :
    (List.ofFn (erase s j)).Sublist (List.ofFn s) := by
  apply List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
  refine ⟨(Fin.castOrderIso (List.length_ofFn (erase s j))).toOrderEmbedding.trans
    (j.succAboveOrderEmb.trans (Fin.castOrderIso (List.length_ofFn s).symm).toOrderEmbedding), ?_⟩
  intro k
  simp only [List.get_ofFn]
  rfl

private def flagLists : {n : ℕ} → Raw K n → FlagIndex n → Fin n → List K
  | 0, _, _, j => Fin.elim0 j
  | _+1, s, p, j => Fin.lastCases (List.ofFn s) (flagLists (erase s p.1) p.2) j

private theorem flagLists_length (s : Raw K n) (p : FlagIndex n) (j : Fin n) :
    (flagLists s p j).length = j.val + 1 := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    induction j using Fin.lastCases with
    | last => simp [flagLists]
    | cast j => simpa [flagLists] using ih (erase s p.1) p.2 j

private theorem flagLists_sublist (s : Raw K n) (p : FlagIndex n) (j : Fin n) :
    (flagLists s p j).Sublist (List.ofFn s) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    induction j using Fin.lastCases with
    | last => simp [flagLists]
    | cast j => simpa [flagLists] using ((ih (erase s p.1) p.2 j).trans (erase_sublist s p.1))

private theorem flagLists_mono (s : Raw K n) (p : FlagIndex n) (j k : Fin n) (h : j ≤ k) :
    (flagLists s p j).Sublist (flagLists s p k) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    induction k using Fin.lastCases with
    | last => simpa only [flagLists, Fin.lastCases_last] using flagLists_sublist s p j
    | cast k =>
      induction j using Fin.lastCases with
      | last => exact (not_lt_of_ge h (Fin.castSucc_lt_last _)).elim
      | cast j =>
        simpa only [flagLists, Fin.lastCases_castSucc] using
          (ih (erase s p.1) p.2 j k (Fin.castSucc_le_castSucc_iff.mp h))

def flag (s : Raw K n) (p : FlagIndex n) : Flag K n where
  face j := ⟨flagLists s p j, by rw [flagLists_length]; omega,
    by rw [flagLists_length]; exact j.isLt⟩
  length_eq := flagLists_length s p
  sub := flagLists_mono s p

/-- The extension of F to tuples of all positive lengths in the induction for S and T. -/
def extendTuple (F : Tuple K N → K) {m : ℕ} (s : Raw K (m+1)) : K :=
  if h : m+1 ≤ N then F ⟨List.ofFn s, by simp, by simpa using h⟩ else s 0

theorem le_extendTuple [Preorder K] {F : Tuple K (N+1) → K} (hF : Cofinal F)
    {m : ℕ} (s : Raw K (m+1)) (h : m+1 ≤ N+1) (j : Fin (m+1)) : s j ≤ extendTuple F s := by
  rw [extendTuple, dif_pos h]
  apply (hF.1 (s j)).trans (hF.2 _ _ ?_)
  exact List.singleton_sublist.mpr ((List.mem_ofFn _ _).mpr ⟨j,rfl⟩)

theorem extendTuple_erase_le [Preorder K] {F : Tuple K (N+1) → K} (hF : Cofinal F)
    {m : ℕ} (s : Raw K (m+2)) (h : m+2 ≤ N+1) (j : Fin (m+2)) :
    extendTuple F (erase s j) ≤ extendTuple F s := by
  rw [extendTuple, dif_pos (show m+1 ≤ N+1 by omega), extendTuple, dif_pos h]
  exact hF.2 _ _ (erase_sublist s j)

private def flagWord (F : ∀ {m}, Raw K (m+1) → K) : {m : ℕ} → Raw K m → FlagIndex m → Raw K m
  | 0, _, _ => Fin.elim0
  | _+1, s, p => append (flagWord F (erase s p.1) p.2) (F s)

private theorem subdivision_word (F : ∀ {m}, Raw K (m+1) → K) (s : Raw K n) :
    subdivision F n (of s) = ∑ p : FlagIndex n, flagSign p • of (flagWord F s p) := by
  induction n with
  | zero =>
    change of s = ∑ p : Unit, (1 : ℤ) • of (Fin.elim0 : Raw K 0)
    simp [Subsingleton.elim s (Fin.elim0 : Raw K 0)]
  | succ n ih =>
    change subdivision F (n+1) (of s) = ∑ p : Fin (n+1) × FlagIndex n,
      ((-1 : ℤ)^p.1.val * (flagSign p.2 * (-1)^n)) • of (append (flagWord F (erase s p.1) p.2) (F s))
    rw [Fintype.sum_prod_type, subdivision_of, boundary_of, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [map_zsmul, ih, map_sum, cone_of, Finset.smul_sum, smul_smul, mul_assoc]

private def widen (t : Tuple K n) (h : n ≤ N) : Tuple K N := ⟨t.val,t.pos,t.le.trans h⟩

private theorem flagWord_eq (F : Tuple K N → K) (s : Raw K n) (p : FlagIndex n) (h : n ≤ N)
    (j : Fin n) : flagWord (extendTuple F) s p j = F (widen ((flag s p).face j) h) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    induction j using Fin.lastCases with
    | last =>
      simp only [flagWord, append, Fin.snoc_last, extendTuple, dif_pos h]
      apply congrArg F
      apply Tuple.ext
      simp [widen, flag, flagLists]
    | cast j =>
      simp only [flagWord, append, Fin.snoc_castSucc]
      rw [ih (erase s p.1) p.2 (Nat.le_trans (Nat.le_succ n) h) j]
      apply congrArg F
      apply Tuple.ext
      simp [widen, flag, flagLists]

/-- The subdivision is indexed by the full flags of s, with multiplicities and signs. -/
theorem subdivision_flags (F : Tuple K (n+1) → K) (s : Raw K (n+1)) :
    subdivision (extendTuple F) (n+1) (of s) =
      ∑ p : FlagIndex (n+1), flagSign p • of (fun j => F ((flag s p).face j)) := by
  rw [subdivision_word]
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg (fun z : Raw K (n+1) => flagSign p • of z)
    (funext (fun j => flagWord_eq F s p le_rfl j))

end Coherence.Chains
