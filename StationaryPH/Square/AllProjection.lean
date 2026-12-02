import StationaryPH.Square.SuccessorProjection

namespace Square.Jensen.Projection
open Set Function
open scoped Ordinal
universe u
noncomputable section

private def V : ℕ → ZFSet.{u}
  | 0 => ∅
  | n+1 => (V n).powerset

private theorem finite_V (n : ℕ) : (V.{u} n).toSet.Finite := by
  induction n with
  | zero => simpa only [V,ZFSet.toSet_empty] using (Set.finite_empty : (∅ : Set ZFSet.{u}).Finite)
  | succ n ih =>
    apply Set.Finite.of_finite_image (f := ZFSet.toSet) _ ZFSet.toSet_injective.injOn
    apply ih.finite_subsets.subset
    rintro s ⟨x,hx,rfl⟩
    exact ZFSet.mem_powerset.1 hx

private theorem mem_V (n : ℕ) (x : ZFSet.{u}) : x ∈ V n ↔ x.rank < n := by
  induction n generalizing x with
  | zero => simp [V]
  | succ n ih =>
    rw [V,ZFSet.mem_powerset,Nat.cast_succ,← Order.succ_eq_add_one,Order.lt_succ_iff,ZFSet.rank_le_iff]
    exact forall_congr' fun z => forall_congr' fun _ => ih z

theorem finite_of_mem_one {a : ZFSet.{u}} (h : a ∈ level 1) : a.toSet.Finite := by
  have lt : a.rank < ω := (ZFSet.rank_lt_of_mem h).trans_le (by simpa only [mul_one] using rank_level_le (1 : Ordinal.{u}))
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.1 lt
  exact (finite_V n).subset fun y hy => (mem_V n y).2 (by rw [← hn]; exact ZFSet.rank_lt_of_mem hy)

/-- Every predicate on the hereditarily finite sets is amenable. -/
theorem amenable_one (A : Set ZFSet.{u}) : Amenable (level 1).toSet A := by
  intro x hx
  let b := x.sep (· ∈ A)
  have sub : b.toSet ⊆ x.toSet := fun _ hz => (ZFSet.mem_sep.1 hz).1
  have fin := (finite_of_mem_one hx).subset sub
  have H {s : Set ZFSet.{u}} (hf : s.Finite) (hs : s ⊆ (level 1).toSet) : ∃ d ∈ level 1, d.toSet = s := by
    induction s,hf using Set.Finite.induction_on with
    | empty => exact ⟨∅,Expression.natCode_mem_closed (level_closed _) ⟨x,hx⟩ 0,ZFSet.toSet_empty⟩
    | @insert z s _ _ ih =>
      obtain ⟨d,hd,rfl⟩ := ih (fun _ h => hs (Set.mem_insert_of_mem _ h))
      exact ⟨Insert.insert z d,Closed.insert (level_closed _) (hs (Set.mem_insert _ _)) hd,
        Set.ext fun _ => ZFSet.mem_insert_iff⟩
  obtain ⟨d,hd,eq⟩ := H fin (fun y hy => level_transitive _ _ hx (sub hy))
  change b ∈ level 1
  exact ZFSet.toSet_injective eq ▸ hd

/-- The bounded-domain form of the amenability criterion at all levels of J. -/
theorem allAmenable_iff (α : Ordinal.{u}) : AllAmenable α ↔ ¬ BoundedSurjection α := by
  refine ⟨AllAmenable.no_bounded_surjection,fun h => ?_⟩
  induction α using Ordinal.limitRecOn with
  | H₁ =>
    intro n P defP p u hu
    exact (ZFSet.not_mem_empty _ (level_zero ▸ hu)).elim
  | H₂ γ _ =>
    rcases eq_or_lt_of_le (Ordinal.zero_le γ) with e | lt
    · subst γ
      rw [Order.succ_eq_add_one,zero_add]
      exact fun _ _ _ _ => amenable_one _
    · exact (h (successor_bounded_surjection lt)).elim
  | H₃ γ lim _ => exact (allAmenable_iff_no_bounded_surjection lim).2 h

end
end Square.Jensen.Projection
