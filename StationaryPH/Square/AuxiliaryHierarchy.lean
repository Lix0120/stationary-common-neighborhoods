import StationaryPH.Square.FiniteClosure
import StationaryPH.Square.JensenHeight

namespace Square.Jensen
open Function Set FiniteClosure
open scoped Ordinal
universe u
noncomputable section

/-- The auxiliary S-hierarchy of Jensen, §2. -/
def aux (ξ : Ordinal.{u}) : ZFSet.{u} := Ordinal.limitRecOn ξ ∅ (fun _ x => FiniteClosure.step x)
  (fun a _ g => ZFSet.sUnion (ZFSet.range (fun i : Iio a => g i.1 i.2)))

theorem aux_zero : aux (0 : Ordinal.{u}) = ∅ := Ordinal.limitRecOn_zero ..
theorem aux_succ (ξ : Ordinal.{u}) : aux (Order.succ ξ) = FiniteClosure.step (aux ξ) := Ordinal.limitRecOn_succ ..
theorem aux_limit {θ : Ordinal.{u}} (h : Order.IsSuccLimit θ) : aux θ = ZFSet.sUnion (ZFSet.range (fun i : Iio θ => aux i.1)) :=
  Ordinal.limitRecOn_limit _ _ _ _ h

theorem mem_aux_limit {θ : Ordinal.{u}} (h : Order.IsSuccLimit θ) {x : ZFSet.{u}} : x ∈ aux θ ↔ ∃ ξ < θ, x ∈ aux ξ := by
  rw [aux_limit h,ZFSet.mem_sUnion]
  exact ⟨fun ⟨_,h,hx⟩ => by obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 h; exact ⟨i.1,i.2,hx⟩,
    fun ⟨ξ,lt,hx⟩ => ⟨aux ξ,ZFSet.mem_range.2 ⟨⟨ξ,lt⟩,rfl⟩,hx⟩⟩

theorem aux_mono {ξ θ : Ordinal.{u}} (h : ξ ≤ θ) : aux ξ ⊆ aux θ := by
  induction θ using Ordinal.limitRecOn generalizing ξ with
  | H₁ => exact (Ordinal.le_zero.1 h) ▸ (fun _ hx => hx)
  | H₂ θ ih =>
    rcases lt_or_eq_of_le h with h | rfl
    · rw [aux_succ]; exact fun _ hx => subset_step _ (ih (Order.lt_succ_iff.1 h) hx)
    · exact fun _ hx => hx
  | H₃ θ lim ih =>
    rcases lt_or_eq_of_le h with h | rfl
    · exact fun _ hx => (mem_aux_limit lim).2 ⟨ξ,h,hx⟩
    · exact fun _ hx => hx

theorem aux_add_nat (ξ : Ordinal.{u}) (n : ℕ) : aux (ξ+n) = (FiniteClosure.step^[n]) (aux ξ) := by
  induction n with
  | zero => simp
  | succ n h => rw [Nat.cast_succ,← add_assoc,← Order.succ_eq_add_one,aux_succ,h,iterate_succ_apply']

theorem mem_aux_add_omega (ξ : Ordinal.{u}) (x : ZFSet.{u}) :
    x ∈ aux (ξ+ω) ↔ ∃ n : ℕ, x ∈ (FiniteClosure.step^[n]) (aux ξ) := by
  rw [mem_aux_limit (Ordinal.isLimit_add _ Ordinal.isLimit_omega0)]
  constructor
  · rintro ⟨i,hi,hx⟩
    obtain ⟨a,ha,hia⟩ := (Ordinal.lt_add_iff Ordinal.omega0_ne_zero).1 hi
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 ha
    exact ⟨n,aux_add_nat ξ n ▸ aux_mono hia hx⟩
  · rintro ⟨n,h⟩
    exact ⟨ξ+n,add_lt_add_left (Ordinal.nat_lt_omega0 n) ξ,(aux_add_nat ξ n).symm ▸ h⟩

/-- Jα = S_(ω·α). -/
theorem aux_omega_mul (α : Ordinal.{u}) : aux (ω * α) = level α := by
  induction α using Ordinal.limitRecOn with
  | H₁ => rw [mul_zero,aux_zero,level_zero]
  | H₂ α ih =>
    apply ZFSet.ext; intro x
    rw [Ordinal.mul_succ,mem_aux_add_omega,ih,level_succ,mem_rud_iff_iter (level_transitive _)]
  | H₃ θ lim ih =>
    apply ZFSet.ext; intro x
    rw [mem_aux_limit (Ordinal.isLimit_mul Ordinal.omega0_pos lim)]
    constructor
    · rintro ⟨i,hi,hx⟩
      obtain ⟨j,hj,lt⟩ := (Ordinal.lt_mul_of_limit lim).1 hi
      exact level_mono hj.le ((ih j hj) ▸ aux_mono lt.le hx)
    · intro hx
      obtain ⟨i,hi,hx⟩ := mem_level.1 hx
      have lt := lim.succ_lt hi
      refine ⟨ω * Order.succ i,(Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono lt,?_⟩
      rw [ih _ lt,level_succ]; exact hx

theorem aux_mem_aux {ξ θ : Ordinal.{u}} (h : ξ < θ) : aux ξ ∈ aux θ :=
  aux_mono (Order.succ_le_iff.2 h) ((aux_succ ξ).symm ▸ mem_self_step _)

end
end Square.Jensen
