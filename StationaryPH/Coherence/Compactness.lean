import StationaryPH.Coherence.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Germ.Basic

namespace Coherence

open Set Filter
universe u v
variable {K : Type u} [LinearOrder K] {A : Type v} [AddCommGroup A] {n : ℕ}

/-- Extension of a tuple by a strictly larger vertex. -/
def snoc {J : Type*} [LinearOrder J] (s : Fin n ↪o J) (b : J) (h : ∀ j, s j < b) :
    Fin (n+1) ↪o J :=
  OrderEmbedding.ofStrictMono (Fin.snoc (α := fun _ => J) s b) (by
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact (lt_irrefl _ hij).elim
      | cast k => simpa using h k
    | cast l =>
      induction i using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
      | cast k => simpa using s.strictMono (Fin.castSucc_lt_castSucc_iff.mp hij))

@[simp] theorem snoc_castSucc {J : Type*} [LinearOrder J] (s : Fin n ↪o J) (b h) (j : Fin n) :
    snoc s b h j.castSucc = s j := by
  change Fin.snoc (α := fun _ => J) s b j.castSucc = s j
  simp

@[simp] theorem snoc_last {J : Type*} [LinearOrder J] (s : Fin n ↪o J) (b h) :
    snoc s b h (Fin.last n) = b := by
  change Fin.snoc (α := fun _ => J) s b (Fin.last n) = b
  simp

theorem face_snoc_castSucc {J : Type*} [LinearOrder J] (s : Fin (n+1) ↪o J) (b h)
    (j : Fin (n+1)) :
    face (snoc s b h) j.castSucc = snoc (face s j) b (fun k => h (j.succAbove k)) := by
  ext k
  induction k using Fin.lastCases with
  | last =>
    change snoc s b h (j.castSucc.succAbove (Fin.last n)) = _
    rw [Fin.succAbove_castSucc_of_le _ _ (Fin.le_last _)]
    simp only [Fin.succ_last, snoc_last]
  | cast l =>
    change snoc s b h (j.castSucc.succAbove l.castSucc) = _
    rw [Fin.castSucc_succAbove_castSucc, snoc_castSucc, snoc_castSucc]
    rfl

theorem face_snoc_last {J : Type*} [LinearOrder J] (s : Fin n ↪o J) (b h) :
    face (snoc s b h) (Fin.last n) = s := by
  ext j
  change snoc s b h ((Fin.last n).succAbove j) = s j
  rw [Fin.succAbove_last_apply, snoc_castSucc]

/-- The value at a finite stage of the compactness argument. -/
noncomputable def localPrimitive (Φ : Family K A (n+1)) (η : K) : Family K A n := by
  classical
  exact fun ξ t => if h : ξ < η ∧ ∀ j, (t j).val < η then
    ((-1 : ℤ)^n) • Φ ξ (snoc t ⟨η,h.1⟩ h.2) else 0

theorem d_localPrimitive (Φ : Family K A (n+1)) (η ξ : K) (t : Fin (n+1) ↪o Ioi ξ)
    (hξη : ξ < η) (ht : ∀ j, (t j).val < η)
    (hd : d Φ ξ (snoc t ⟨η,hξη⟩ ht) = 0) :
    d (localPrimitive Φ η) ξ t = Φ ξ t := by
  classical
  let b : Ioi ξ := ⟨η,hξη⟩
  let U := ∑ j : Fin (n+1), (-1 : ℤ)^j.val • Φ ξ (face (snoc t b ht) j.castSucc)
  have hd' : U + ((-1 : ℤ)^(n+1)) • Φ ξ t = 0 := by
    simpa only [d, Fin.sum_univ_castSucc, face_snoc_last, Fin.val_last, Fin.coe_castSucc, U] using hd
  have hU : U = (-1 : ℤ)^n • Φ ξ t := by
    simpa [pow_succ] using eq_neg_of_add_eq_zero_left hd'
  calc
    d (localPrimitive Φ η) ξ t = (-1 : ℤ)^n • U := by
      dsimp only [d, U]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have h : ξ < η ∧ ∀ k, ((face t j) k).val < η := ⟨hξη, fun k => ht (j.succAbove k)⟩
      rw [localPrimitive, dif_pos h, face_snoc_castSucc]
      exact smul_comm _ _ _
    _ = Φ ξ t := by rw [hU, smul_smul, ← mul_pow]; simp

private def appendBelow (s : Fin (n+1) ↪o K) (η : K) (ht : ∀ j, s j < η)
    (ξ : Below s) : Below (snoc s η ht) :=
  ⟨ξ.1, fun j => by
    induction j using Fin.lastCases with
    | last => simpa using (ξ.2 0).trans (ht 0)
    | cast j => simpa using ξ.2 j⟩

private theorem above_snoc (s : Fin (n+1) ↪o K) (η : K) (ht : ∀ j, s j < η) (ξ : Below s) :
    above (snoc s η ht) (appendBelow s η ht ξ) =
      snoc (above s ξ) ⟨η,(ξ.2 0).trans (ht 0)⟩ (fun j => ht j) := by
  apply DFunLike.ext
  intro j
  apply Subtype.ext
  change snoc s η ht j = (snoc (above s ξ) _ _ j).val
  induction j using Fin.lastCases with
  | last => simp only [snoc_last]
  | cast j => simp only [snoc_castSucc]; rfl

private theorem bounded_localPrimitive {N : ℕ} (Φ : Family K A (n+1))
    (hΦ : BoundedErrors N (d Φ) 0) (s : Fin (n+1) ↪o K) (η : K) (ht : ∀ j, s j < η) :
    (errors (d (localPrimitive Φ η)) Φ s).encard ≤ N := by
  let f := appendBelow s η ht
  apply le_trans _ (hΦ (snoc s η ht))
  apply encard_le_encard_of_injOn (f := f)
  · intro ξ he herr
    apply he
    change d Φ ξ.val (above (snoc s η ht) (appendBelow s η ht ξ)) = 0 at herr
    rw [above_snoc] at herr
    exact d_localPrimitive Φ η ξ.1 (above s ξ) ((ξ.2 0).trans (ht 0)) (fun j => ht j) herr
  · intro x _ y _ h
    exact Subtype.ext (congrArg (fun ξ : Below (snoc s η ht) => ξ.val) h)

/-- The diagonal embedding into the ultrapower. -/
def germConst (U : Ultrafilter K) : A →+ Germ (U : Filter K) A where
  toFun := Germ.const
  map_zero' := rfl
  map_add' _ _ := rfl

omit [LinearOrder K] in
theorem germConst_injective (U : Ultrafilter K) : Function.Injective (germConst (A := A) U) :=
  fun _ _ h => Germ.const_inj.mp h

private def germFamily (U : Ultrafilter K) (φ : K → Family K A n) :
    Family K (Germ (U : Filter K) A) n := fun ξ s => Germ.ofFun (fun η => φ η ξ s)

private theorem d_germFamily (U : Ultrafilter K) (φ : K → Family K A n) :
    d (germFamily U φ) = germFamily U (fun η => d (φ η)) := by
  funext ξ s
  let π := Germ.coeAddHom (U : Filter K) (M := A)
  change (∑ j, ((-1 : ℤ)^j.val) • π (fun η => φ η ξ (face s j))) = π (fun η => d (φ η) ξ s)
  have h : (fun η => d (φ η) ξ s) =
      ∑ j, ((-1 : ℤ)^j.val) • (fun η => φ η ξ (face s j)) := by
    funext η
    simp only [d, Finset.sum_apply, Pi.smul_apply]
  rw [h, map_sum]
  simp only [map_zsmul]

/-- Compactness in an ultrapower of `A`, using an ultrafilter containing all final segments. -/
theorem exists_ultrapower_primitive [Nonempty K] [NoMaxOrder K] {N : ℕ}
    (Φ : Family K A (n+1)) (hΦ : BoundedErrors N (d Φ) 0) :
    ∃ (U : Ultrafilter K) (Ψ : Family K (Germ (U : Filter K) A) n),
      BoundedErrors N (d Ψ) (fun ξ s => germConst U (Φ ξ s)) := by
  classical
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter K)
  refine ⟨U, germFamily U (localPrimitive Φ), ?_⟩
  intro s
  rw [d_germFamily]
  by_contra! hsize
  have hk : ((N+1 : ℕ) : ℕ∞) ≤ _ := ENat.add_one_le_iff (ENat.coe_ne_top N) |>.mpr hsize
  obtain ⟨E,hE,hcard⟩ := exists_subset_encard_eq hk
  have he (ξ : Below s) (hξ : ξ ∈ E) : ∀ᶠ η in U, ξ ∈ errors (d (localPrimitive Φ η)) Φ s := by
    have hn := hE hξ
    apply Ultrafilter.eventually_not.mpr
    intro h
    exact hn (Germ.coe_eq.mpr h)
  have hall := (finite_of_encard_eq_coe hcard).eventually_all.mpr he
  have hgt : ∀ᶠ η in U, ∀ j, s j < η := Filter.eventually_all.mpr fun j => hU (eventually_gt_atTop (s j))
  obtain ⟨η,hη,hj⟩ := (hall.and hgt).exists
  have h := (encard_le_encard hη).trans (bounded_localPrimitive Φ hΦ s η hj)
  rw [hcard] at h
  exact Nat.not_succ_le_self N (by exact_mod_cast h)

end Coherence
