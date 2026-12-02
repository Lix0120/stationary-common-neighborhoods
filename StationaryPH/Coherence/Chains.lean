import StationaryPH.Coherence.Differential
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.Data.Fin.Tuple.Basic

/-! The formal sums and homotopy in the proof of Theorem 6.6. -/

namespace Coherence
namespace Chains

open FreeAbelianGroup
universe u v
variable {K : Type u} {n : ℕ}

abbrev Raw (K : Type u) (n : ℕ) := Fin n → K
abbrev Chain (K : Type u) (n : ℕ) := FreeAbelianGroup (Raw K n)

def erase (s : Raw K (n+1)) (j : Fin (n+1)) : Raw K n := fun k => s (j.succAbove k)

def append (s : Raw K n) (b : K) : Raw K (n+1) := Fin.snoc (α := fun _ => K) s b

@[simp] theorem erase_append_last (s : Raw K n) (b : K) : erase (append s b) (Fin.last n) = s := by
  funext j
  simp [erase, append, Fin.succAbove_last_apply]

@[simp] theorem erase_append_cast (s : Raw K (n+1)) (b : K) (j : Fin (n+1)) :
    erase (append s b) j.castSucc = append (erase s j) b := by
  funext k
  induction k using Fin.lastCases with
  | last => simp [erase, append, Fin.succAbove_castSucc_of_le _ _ (Fin.le_last _)]
  | cast k => simp [erase, append, Fin.castSucc_succAbove_castSucc]

noncomputable def boundary (n : ℕ) : Chain K (n+1) →+ Chain K n :=
  lift fun s => ∑ j, (-1 : ℤ)^j.val • of (erase s j)

private noncomputable def appendHom (n : ℕ) (b : K) : Chain K n →+ Chain K (n+1) :=
  lift fun s => of (append s b)

noncomputable def cone (n : ℕ) (b : K) : Chain K n →+ Chain K (n+1) :=
  (-1 : ℤ)^n • appendHom n b

@[simp] theorem boundary_of (s : Raw K (n+1)) : boundary n (of s) = ∑ j, (-1 : ℤ)^j.val • of (erase s j) :=
  lift.of _ _

@[simp] theorem cone_of (s : Raw K n) (b : K) : cone n b (of s) = (-1 : ℤ)^n • of (append s b) := by
  change (-1 : ℤ)^n • appendHom n b (of s) = _
  rw [appendHom, FreeAbelianGroup.lift.of]

private theorem boundary_append (s : Raw K (n+1)) (b : K) :
    boundary (n+1) (of (append s b)) = appendHom n b (boundary n (of s)) + (-1 : ℤ)^(n+1) • of s := by
  rw [boundary_of, Fin.sum_univ_castSucc, boundary_of, map_sum]
  simp [appendHom]

theorem boundary_cone_zero (b : K) (u : Chain K 0) : boundary 0 (cone 0 b u) = u := by
  suffices h : (boundary 0).comp (cone 0 b) = AddMonoidHom.id (Chain K 0) from DFunLike.congr_fun h u
  apply FreeAbelianGroup.lift.ext
  intro s
  simp [AddMonoidHom.comp_apply, Fin.sum_univ_succ, Subsingleton.elim (erase (append s b) 0) s]

/-- Equation (6.4) on formal sums of tuples. -/
theorem boundary_cone (b : K) (u : Chain K (n+1)) :
    boundary (n+1) (cone (n+1) b u) + cone n b (boundary n u) = u := by
  suffices h : (boundary (n+1)).comp (cone (n+1) b) + (cone n b).comp (boundary n) = AddMonoidHom.id _ from
    DFunLike.congr_fun h u
  apply FreeAbelianGroup.lift.ext
  intro s
  change boundary (n+1) (cone (n+1) b (of s)) + ((-1 : ℤ)^n) • appendHom n b (boundary n (of s)) = of s
  rw [cone_of, map_zsmul, boundary_append, smul_add, smul_smul, ← mul_pow]
  simp [pow_succ]

private theorem erase_erase (s : Raw K (n+2)) {i j : Fin (n+1)} (h : i ≤ j) :
    erase (erase s i.castSucc) j = erase (erase s j.succ) i := by
  funext k
  exact congrArg s (DFunLike.congr_fun (Coherence.face_face (OrderEmbedding.ofStrictMono (id : Fin (n+2) → _) strictMono_id) h) k)

theorem boundary_boundary (u : Chain K (n+2)) : boundary n (boundary (n+1) u) = 0 := by
  suffices h : (boundary n).comp (boundary (n+1)) = (0 : Chain K (n+2) →+ Chain K n) from DFunLike.congr_fun h u
  apply FreeAbelianGroup.lift.ext
  intro s
  simp only [AddMonoidHom.comp_apply, boundary_of, map_sum, map_zsmul, AddMonoidHom.zero_apply]
  exact Coherence.sum_sum_faces _ (fun i j h => congrArg of (erase_erase s h))

variable (F : ∀ {m}, Raw K (m+1) → K)

noncomputable def subdivision : (m : ℕ) → Chain K m →+ Chain K m
  | 0 => AddMonoidHom.id _
  | m+1 => lift fun s => cone m (F s) (subdivision m (boundary m (of s)))

noncomputable def homotopy : (m : ℕ) → Chain K m →+ Chain K (m+1)
  | 0 => 0
  | m+1 => lift fun s => -cone (m+1) (F s) (of s + homotopy m (boundary m (of s)))

@[simp] theorem subdivision_of (s : Raw K (n+1)) : subdivision F (n+1) (of s) =
    cone n (F s) (subdivision F n (boundary n (of s))) := lift.of _ _

@[simp] theorem homotopy_of (s : Raw K (n+1)) : homotopy F (n+1) (of s) =
    -cone (n+1) (F s) (of s + homotopy F n (boundary n (of s))) := lift.of _ _

/-- The first identity of (6.5). -/
theorem boundary_subdivision (n : ℕ) (u : Chain K (n+1)) :
    boundary n (subdivision F (n+1) u) = subdivision F n (boundary n u) := by
  induction n with
  | zero =>
    suffices h : (boundary 0).comp (subdivision F 1) = (subdivision F 0).comp (boundary 0) from DFunLike.congr_fun h u
    apply FreeAbelianGroup.lift.ext
    intro s
    simp only [AddMonoidHom.comp_apply, subdivision_of, boundary_cone_zero]
  | succ n ih =>
    suffices h : (boundary (n+1)).comp (subdivision F (n+2)) = (subdivision F (n+1)).comp (boundary (n+1)) from DFunLike.congr_fun h u
    apply FreeAbelianGroup.lift.ext
    intro s
    simp only [AddMonoidHom.comp_apply, subdivision_of]
    simpa only [ih, boundary_boundary, map_zero, add_zero] using
      boundary_cone (F s) (subdivision F (n+1) (boundary (n+1) (of s)))

/-- The second identity of (6.5). -/
theorem boundary_homotopy (n : ℕ) (u : Chain K (n+1)) :
    boundary (n+1) (homotopy F (n+1) u) + homotopy F n (boundary n u) = subdivision F (n+1) u - u := by
  induction n with
  | zero =>
    suffices h : (boundary 1).comp (homotopy F 1) + (homotopy F 0).comp (boundary 0) = subdivision F 1 - AddMonoidHom.id _ from DFunLike.congr_fun h u
    apply FreeAbelianGroup.lift.ext
    intro s
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, homotopy_of, subdivision_of, map_neg]
    change -boundary 1 (cone 1 (F s) (of s + 0)) + 0 = cone 0 (F s) (boundary 0 (of s)) - of s
    simp only [add_zero]
    have h := boundary_cone (F s) (of s)
    rw [eq_sub_of_add_eq h]
    abel
  | succ n ih =>
    suffices h : (boundary (n+2)).comp (homotopy F (n+2)) + (homotopy F (n+1)).comp (boundary (n+1)) = subdivision F (n+2) - AddMonoidHom.id _ from DFunLike.congr_fun h u
    apply FreeAbelianGroup.lift.ext
    intro s
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, homotopy_of, subdivision_of, map_neg]
    let z := of s + homotopy F (n+1) (boundary (n+1) (of s))
    have hz : boundary (n+1) z = subdivision F (n+1) (boundary (n+1) (of s)) := by
      have h := ih (boundary (n+1) (of s))
      simp only [boundary_boundary, map_zero, add_zero] at h
      rw [show boundary (n+1) z = _ from map_add _ _ _, h]
      abel
    have h := boundary_cone (F s) z
    rw [hz] at h
    rw [eq_sub_of_add_eq h]
    dsimp only [z]
    abel

end Chains
end Coherence
