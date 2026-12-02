import StationaryPH.Extraction.Basic
import Mathlib.SetTheory.Cardinal.Cofinality

namespace Extraction

open Set Cardinal
universe u
variable {α : Type u} {κ : Cardinal.{u}}

theorem countablyComplete_of_complete {I : Ideal α} (hu : ℵ₀ < κ) (hc : I.Complete κ) :
    I.CountablyComplete := by
  intro A hA
  apply I.subset _ (hc (ULift.{u} ℕ) (by simpa using hu) (fun j => A j.down) (fun j => hA j.down))
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨⟨n⟩, hn⟩

theorem singleton_null_of_uniform {I : Ideal α} (hu : ℵ₀ < κ) (hI : I.Uniform κ) (x : α) :
    I.Null {x} := hI _ (by simpa using one_lt_aleph0.trans hu)

theorem mk_finset_lt {τ : Type u} (hu : ℵ₀ < κ) (ht : #τ < κ) : #(Finset τ) < κ := by
  cases finite_or_infinite τ with
  | inl h =>
    letI := Fintype.ofFinite τ
    exact mk_lt_aleph0.trans hu
  | inr h => rwa [mk_finset_of_infinite]

theorem mk_Iic_lt (hu : ℵ₀ < κ) (x : κ.ord.toType) : #(Iic x) < κ := by
  letI := Cardinal.noMaxOrder hu.le
  obtain ⟨y, hy⟩ := exists_gt x
  exact (mk_le_mk_of_subset (Iic_subset_Iio.mpr hy)).trans_lt (mk_Iio_ord_toType y)

/-- A proper uniform κ-complete ideal on an uncountable κ gives regularity of κ. -/
theorem Ideal.isRegular {I : Ideal κ.ord.toType} (hu : ℵ₀ < κ)
    (hI : I.Uniform κ) (hc : I.Complete κ) : κ.IsRegular := by
  refine ⟨hu.le,?_⟩
  rw [Ordinal.cof_eq_cof_toType,Order.le_cof]
  intro S hS
  by_contra! small
  apply I.proper
  apply I.subset _ (hc S small (fun s => Iic s.1) (fun s => hI _ (mk_Iic_lt hu s.1)))
  intro x _
  obtain ⟨s,hs,hxs⟩ := hS x
  exact mem_iUnion.2 ⟨⟨s,hs⟩,hxs⟩

/-- A schedule for the recursion in Theorem 4.1. Every finite request occurs
at κ many stages strictly above every index in the request. -/
theorem exists_schedule (hu : ℵ₀ < κ) :
    ∃ h : κ.ord.toType → Finset κ.ord.toType,
      ∀ a, #{t // h t = a ∧ ∀ j ∈ a, j < t} = κ := by
  classical
  let K := κ.ord.toType
  have hK : #K = κ := mk_ord_toType κ
  haveI : Infinite K := infinite_iff.mpr (hK.symm ▸ hu.le)
  obtain ⟨e⟩ : Nonempty ((Finset K × K) ≃ K) := by
    apply Cardinal.eq.mp
    simp [mk_prod, mk_finset_of_infinite, mul_eq_self (aleph0_le_mk K)]
  let h (t : K) := (e.symm t).1
  refine ⟨h, fun a => ?_⟩
  let S := {t : K | h t = a}
  have hS : κ ≤ #S := by
    let f (z : K) : S := ⟨e (a,z), by simp [h, S]⟩
    rw [← hK]
    apply mk_le_of_injective (f := f)
    intro x y he
    exact congrArg Prod.snd (e.injective (congrArg Subtype.val he))
  obtain ⟨b, hb⟩ : ∃ b : K, ∀ j ∈ a, j ≤ b := by
    rcases a.eq_empty_or_nonempty with rfl | ha
    · exact ⟨Classical.arbitrary K, by simp⟩
    · exact ⟨a.max' ha, fun j hj => Finset.le_max' a j hj⟩
  let T := {t : K | h t = a ∧ ∀ j ∈ a, j < t}
  change #T = κ
  apply le_antisymm ((mk_set_le T).trans_eq hK)
  by_contra! ht
  have hd : S \ Iic b ⊆ T := fun t htt =>
    ⟨htt.1, fun j hj => lt_of_le_of_lt (hb j hj) (lt_of_not_ge htt.2)⟩
  exact (not_lt_of_ge (hS.trans (le_mk_diff_add_mk S (Iic b))))
    (add_lt_of_lt hu.le ((mk_le_mk_of_subset hd).trans_lt ht) (mk_Iic_lt hu b))

end Extraction
