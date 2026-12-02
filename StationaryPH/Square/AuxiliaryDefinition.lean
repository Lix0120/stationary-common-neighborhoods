import StationaryPH.Square.AuxiliaryHistory
open scoped Ordinal

namespace Square.Jensen.Auxiliary
open Set Forcing Forcing.SetFormula FirstOrder
open Constructible (ordinal)
universe u
noncomputable section

private theorem transitive_level (α : Ordinal.{u}) : Transitive (level α).toSet := fun {_ _} h hz => level_transitive α _ h hz

theorem graph_succ (ξ : Ordinal.{u}) : graph (Order.succ ξ) = Insert.insert (ZFSet.pair (ordinal ξ) (aux ξ)) (graph ξ) := by
  apply ZFSet.ext; intro z
  simp only [graph,ZFSet.mem_range,ZFSet.mem_insert_iff]
  constructor
  · rintro ⟨⟨j,hj⟩,e⟩
    exact (lt_or_eq_of_le (Order.lt_succ_iff.1 (show j < Order.succ ξ from hj))).elim (fun h => Or.inr ⟨⟨j,h⟩,e⟩) (fun h => Or.inl (h ▸ e.symm))
  · rintro (rfl | ⟨⟨j,hj⟩,e⟩)
    · exact ⟨⟨ξ,Order.lt_succ ξ⟩,rfl⟩
    · exact ⟨⟨j,(show j < ξ from hj).trans (Order.lt_succ ξ)⟩,e⟩

private theorem decompose {ξ α : Ordinal.{u}} (h : ξ < ω * α) : ∃ β < α, ∃ n : ℕ, ω * β + n = ξ := by
  obtain ⟨n,he⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt ξ Ordinal.omega0_ne_zero)
  exact ⟨ξ / ω,(Ordinal.div_lt Ordinal.omega0_ne_zero).2 h,n,he ▸ Ordinal.div_add_mod ξ ω⟩

private theorem history_mem_succ (α : Ordinal.{u}) : ∀ n : ℕ, graph (ω * α + n) ∈ level (Order.succ α) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    let W := (level α).toSet
    have tr : Transitive W := transitive_level α
    have has {ξ : Ordinal.{u}} (lt : ξ < ω*α) : graph ξ ∈ W := by
      obtain ⟨β,hβ,n,rfl⟩ := decompose lt
      exact level_mono (Order.succ_le_iff.2 hβ) (ih β hβ n)
    have base : graph (ω*α) ∈ level (Order.succ α) := by
      let φ : Fml (Unit ⊕ Empty) := exSets fun l i => exSets fun m y =>
        ordinalF (m i) ⊓ (isPair (m (l (Sum.inl ()))) (m i) y ⊓ formula.{u} (m i) y)
      rw [level_succ]
      apply Def_subset_rud
      apply Constructible.definable_subset _ φ Empty.elim
      · intro z
        simp only [φ,realize_exSets,Language.Formula.realize_inf,realize_ordinalF tr,realize_isPair tr,
          extend,Sum.elim_inr,Sum.elim_inl,graph,ZFSet.mem_range]
        constructor
        · rintro ⟨t,he⟩
          let i : W := ⟨ordinal t.1,(ordinal_mem_level _ _).2 t.2⟩
          let y : W := ⟨aux t.1,show aux t.1 ∈ level α from aux_omega_mul α ▸ aux_mem_aux t.2⟩
          exact ⟨i,y,Constructible.ordinal_isOrdinal _,he.symm,realize_of_graph tr _ rfl (has t.2) rfl⟩
        · rintro ⟨i,y,ho,he,hy⟩
          have oi := (Constructible.ordinal_rank_eq ho).symm
          have h := eq_aux_of_realize tr _ oi hy
          have lt := (ordinal_mem_level _ _).1 (oi ▸ i.2 : ordinal i.1.rank ∈ level α)
          exact ⟨⟨i.1.rank,lt⟩,(congrArg₂ ZFSet.pair oi.symm h.symm).trans he.symm⟩
      · intro z hz
        obtain ⟨t,rfl⟩ := ZFSet.mem_range.1 hz
        exact Closed.pairCode (level_closed _) ((ordinal_mem_level _ _).2 t.2) (aux_omega_mul α ▸ aux_mem_aux t.2)
    intro n
    induction n with
    | zero => simpa using base
    | succ n h =>
      let ξ := ω * α + n
      have lt : ξ < ω * Order.succ α := by rw [Ordinal.mul_succ]; exact add_lt_add_left (Ordinal.nat_lt_omega0 n) _
      rw [Nat.cast_succ,← add_assoc,← Order.succ_eq_add_one,graph_succ]
      exact Closed.insert (level_closed _) (Closed.pairCode (level_closed _) ((ordinal_mem_level _ _).2 lt)
        (aux_omega_mul (Order.succ α) ▸ aux_mem_aux lt)) h

/-- Jensen, Lemma 2.2. The auxiliary history below ξ is in Jα for ξ < ω·α. -/
theorem graph_mem {α ξ : Ordinal.{u}} (h : ξ < ω * α) : graph ξ ∈ level α := by
  obtain ⟨β,hβ,n,rfl⟩ := decompose h
  exact level_mono (Order.succ_le_iff.2 hβ) (history_mem_succ β n)

/-- Uniform Σ₁ definition of ξ ↦ Sξ over Jα. -/
theorem realize_in_level {α ξ : Ordinal.{u}} {ι : Type} (ρ : ι → (level α).toSet) (i y : ι)
    (hi : (ρ i).1 = ordinal ξ) : (formula.{u} i y).Realize ρ ↔ (ρ y).1 = aux ξ :=
  ⟨eq_aux_of_realize (transitive_level _) ρ hi,realize_of_graph (transitive_level _) ρ hi
    (graph_mem ((ordinal_mem_level _ _).1 (hi ▸ (ρ i).2 : ordinal ξ ∈ level α)))⟩

end
end Square.Jensen.Auxiliary
