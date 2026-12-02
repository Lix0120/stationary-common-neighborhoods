import StationaryPH.Coherence.Chains
import StationaryPH.Coherence.Triviality

namespace Coherence
namespace Chains

open Set FreeAbelianGroup
universe u v
variable {K : Type u} [LinearOrder K] {A : Type v} [AddCommGroup A] {n : ℕ}

/-- Evaluation on a tuple, with zero on repetitions and outside the row domain. -/
noncomputable def value (Φ : Family K A n) (ξ : K) (s : Raw K n) : A := by
  classical
  exact if h : StrictMono s ∧ ∀ j, ξ < s j then
    Φ ξ (OrderEmbedding.ofStrictMono (fun j => (⟨s j, h.2 j⟩ : Ioi ξ)) (fun _ _ h' => h.1 h')) else 0

noncomputable def evaluate (Φ : Family K A n) (ξ : K) : Chain K n →+ A := lift (value Φ ξ)

@[simp] theorem evaluate_of (Φ : Family K A n) (ξ : K) (s : Raw K n) : evaluate Φ ξ (of s) = value Φ ξ s :=
  lift.of _ _

theorem value_embedding (Φ : Family K A n) (ξ : K) (s : Fin n ↪o Ioi ξ) :
    value Φ ξ (fun j => (s j).1) = Φ ξ s := by
  have hm : StrictMono (fun j => (s j).1) := fun _ _ h => s.strictMono h
  rw [value, dif_pos ⟨hm, fun j => (s j).2⟩]
  rfl

omit [LinearOrder K] in
private theorem erase_eq_of_adjacent_eq (s : Raw K (n+1)) (j : Fin n) (h : s j.castSucc = s j.succ) :
    erase s j.castSucc = erase s j.succ := by
  funext k
  by_cases he : k = j
  · subst k
    simpa [erase, Fin.succAbove, Fin.lt_def] using h.symm
  · have hk : (k : ℕ) ≠ j := fun e => he (Fin.ext e)
    have hiff : k.castSucc < j.castSucc ↔ k.castSucc < j.succ := by
      simp only [Fin.lt_def, Fin.coe_castSucc, Fin.val_succ]
      omega
    simp only [erase, Fin.succAbove, hiff]

private theorem not_strict_erase (s : Raw K (n+1)) (j : Fin n) (hs : s j.castSucc = s j.succ)
    {i : Fin (n+1)} (ha : i ≠ j.castSucc) (hb : i ≠ j.succ) : ¬StrictMono (erase s i) := by
  intro h
  obtain ⟨x,hx⟩ := Fin.exists_succAbove_eq ha.symm
  obtain ⟨y,hy⟩ := Fin.exists_succAbove_eq hb.symm
  have hxy : erase s i x = erase s i y := by simp [erase,hx,hy,hs]
  have e := h.injective hxy
  exact (Fin.castSucc_lt_succ j).ne (hx.symm.trans ((congrArg i.succAbove e).trans hy))

/-- A repeated adjacent vertex gives two equal faces with opposite signs. -/
theorem evaluate_boundary (Φ : Family K A n) (ξ : K) (s : Raw K (n+1))
    (hm : Monotone s) (hl : ∀ j, ξ < s j) :
    evaluate Φ ξ (boundary n (of s)) = value (d Φ) ξ s := by
  classical
  rw [boundary_of, map_sum]
  simp only [map_zsmul, evaluate_of]
  by_cases hs : StrictMono s
  · rw [value, dif_pos ⟨hs,hl⟩, d]
    apply Finset.sum_congr rfl
    intro j _
    have hj : StrictMono (erase s j) := hs.comp (Fin.strictMono_succAbove j)
    rw [value, dif_pos ⟨hj, fun k => hl (j.succAbove k)⟩]
    rfl
  · obtain ⟨j,hj⟩ : ∃ j : Fin n, s j.castSucc = s j.succ := by
      by_contra! hh
      exact hs (Fin.strictMono_iff_lt_succ.mpr fun j => (hm (Fin.castSucc_lt_succ j).le).lt_of_ne (hh j))
    let a := j.castSucc
    let b := j.succ
    let v (i : Fin (n+1)) := (-1 : ℤ)^i.val • value Φ ξ (erase s i)
    have hab : a ≠ b := Fin.ne_of_lt (Fin.castSucc_lt_succ j)
    have hv (i : Fin (n+1)) (ha : i ≠ a) (hb : i ≠ b) : v i = 0 := by
      have h := not_strict_erase s j hj ha hb
      simp [v,value,h]
    have hsum : ∑ i, v i = ∑ i ∈ ({a,b} : Finset (Fin (n+1))), v i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      exact hv i (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h))
    change (∑ i, v i) = _
    rw [hsum, Finset.sum_pair hab]
    have he := erase_eq_of_adjacent_eq s j hj
    rw [show value (d Φ) ξ s = 0 by simp [value,hs]]
    simp [v,a,b,he,pow_succ]

def rawSupport (Φ : Family K A n) (s : Raw K n) : Set K := {ξ | value Φ ξ s ≠ 0}

theorem rawSupport_finite (Φ : Family K A n) (hΦ : ModFinite Φ 0) (s : Raw K n) : (rawSupport Φ s).Finite := by
  classical
  by_cases hs : StrictMono s
  · let t := OrderEmbedding.ofStrictMono s hs
    apply ((hΦ t).image Subtype.val).subset
    intro ξ hξ
    by_cases hl : ∀ j, ξ < s j
    · refine ⟨⟨ξ,hl⟩, ?_,rfl⟩
      change value Φ ξ s ≠ 0 at hξ
      rwa [value, dif_pos ⟨hs,hl⟩] at hξ
    · exact (hξ (by simp [value,hl])).elim
  · apply Set.finite_empty.subset
    intro ξ hξ
    exact hξ (by simp [value,hs])

end Chains
end Coherence
