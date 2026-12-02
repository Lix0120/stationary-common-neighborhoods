import StationaryPH.Square.GodelHierarchy
open scoped Ordinal

namespace Square.Jensen
open Set FirstOrder Forcing Forcing.SetFormula
universe u
noncomputable section

private theorem transitive_godel (α : Ordinal.{u}) : Transitive (Constructible.level α).toSet :=
  fun {_ _} h hz => Constructible.level_transitive α _ h hz

private theorem Rud.mem_next {n : ℕ} (g : Rud n) {α : Ordinal.{u}} (v : Fin n → ZFSet.{u})
    (hv : ∀ i, v i ∈ Constructible.level α) (sub : g.eval v ⊆ Constructible.level α) :
    g.eval v ∈ Constructible.level (Order.succ α) := by
  rw [Constructible.level_succ]
  let P := g.simple.mem (Sum.inr : Fin n → Unit ⊕ Fin n) (Sum.inl ())
  let p (i) : (Constructible.level α).toSet := ⟨v i,hv i⟩
  apply Constructible.definable_subset sub (P.choose.formula id) p
  intro z
  let ρ := Sum.elim (fun _ : Unit => z) p
  exact ((Delta.absolute (transitive_godel α) id P.choose ρ).trans (P.choose_spec _)).symm

/-- A rudimentary operation raises the constructible level by a fixed
finite number depending on the operation. -/
theorem Rud.finite_increase {n : ℕ} (g : Rud n) : ∃ k : ℕ, ∀ (α : Ordinal.{u}) (v : Fin n → ZFSet.{u}),
    (∀ i, v i ∈ Constructible.level α) → g.eval v ∈ Constructible.level (α + k) := by
  induction g with
  | proj i => exact ⟨0,fun α v hv => by simpa only [Nat.cast_zero,add_zero,Rud.eval] using hv i⟩
  | diff i j =>
    refine ⟨1,fun α v hv => ?_⟩
    rw [Nat.cast_one,← Order.succ_eq_add_one]
    apply (Rud.diff i j).mem_next v hv
    exact fun _ h => Constructible.level_transitive α _ (hv i) (ZFSet.mem_diff.1 h).1
  | pair i j =>
    refine ⟨1,fun α v hv => ?_⟩
    rw [Nat.cast_one,← Order.succ_eq_add_one]
    apply (Rud.pair i j).mem_next v hv
    exact fun _ h => (ZFSet.mem_pair.1 h).elim (fun e => e.symm ▸ hv i) (fun e => e.symm ▸ hv j)
  | @comp m n g t ihg iht =>
    obtain ⟨k,hk⟩ := ihg
    choose s hs using iht
    let a := Finset.univ.sup s
    refine ⟨a+k,fun α v hv => ?_⟩
    rw [Nat.cast_add,← add_assoc]
    exact hk _ _ (fun i => Constructible.level_mono (add_le_add_left
      (Nat.cast_le.2 (Finset.le_sup (f := s) (Finset.mem_univ i))) α) (hs i α v hv))
  | @union n g ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k+1,fun α v hv => ?_⟩
    rw [Nat.cast_succ,← add_assoc]
    apply (Rud.union g).mem_next v (fun i => Constructible.level_mono (Ordinal.le_add_right _ _) (hv i))
    intro z hz
    obtain ⟨y,hy,hz⟩ := ZFSet.mem_sUnion.1 hz
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.1 hy
    exact Constructible.level_transitive _ _ (hk α (Fin.cons x.1 (Fin.tail v)) (Fin.cases
      (Constructible.level_transitive α _ (hv 0) x.2) (fun i => hv i.succ))) hz

theorem godel_closed_of_limit {η : Ordinal.{u}} (hη : Order.IsSuccLimit η) : Closed (Constructible.level η).toSet := by
  intro n g v hv
  choose β hβ hm using fun i => Constructible.mem_level.1 (hv i)
  let f (i : Fin n) := Order.succ (β i)
  let δ := Finset.univ.sup f
  have small : δ < η := (Finset.sup_lt_iff hη.bot_lt).2 (fun i _ => hη.succ_lt (hβ i))
  have hx (i) : v i ∈ Constructible.level δ := Constructible.level_mono (Finset.le_sup (f := f) (Finset.mem_univ i))
    (Constructible.level_succ (β i) ▸ hm i)
  obtain ⟨k,h⟩ := g.finite_increase
  apply Constructible.level_mono _ (h δ v hx)
  apply le_of_lt
  clear h
  induction k with
  | zero => simpa only [Nat.cast_zero,add_zero] using small
  | succ n ih => rw [Nat.cast_succ,← add_assoc]; exact hη.succ_lt ih

theorem godel_closed_omega_mul (α : Ordinal.{u}) : Closed (Constructible.level (ω * α)).toSet := by
  rcases (Ordinal.zero_le α).eq_or_lt with e | h
  · subst α; rw [mul_zero,Constructible.level_zero,← level_zero]; exact level_closed _
  · exact godel_closed_of_limit (Ordinal.isLimit_mul_left Ordinal.isLimit_omega0 h)

end
end Square.Jensen
