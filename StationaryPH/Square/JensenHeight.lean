import StationaryPH.Square.RudFormula

namespace Square.Jensen
open Set Forcing Forcing.SetFormula
open Constructible (ordinal mem_ordinal ordinal_rank_eq ordinal_isOrdinal rank_ordinal)
open scoped Ordinal
universe u
noncomputable section

/-- Jensen, Lemma 1.1. Each rudimentary function adds at most a fixed finite amount
to the maximum of the ranks of the arguments. -/
theorem Rud.rank_bound {n : ℕ} (f : Rud n) :
    ∃ d : ℕ, ∀ (α : Ordinal.{u}) (x : Fin n → ZFSet.{u}), (∀ i, (x i).rank ≤ α) →
      (f.eval x).rank ≤ α + d := by
  induction f with
  | proj i => exact ⟨0,fun α x h => by simpa [Rud.eval] using h i⟩
  | diff i j =>
    refine ⟨0,fun α x h => ?_⟩
    simpa only [Nat.cast_zero,add_zero] using
      (ZFSet.rank_mono (show x i \ x j ⊆ x i from fun _ hy => (ZFSet.mem_diff.1 hy).1)).trans (h i)
  | pair i j =>
    refine ⟨1,fun α x h => ?_⟩
    rw [Rud.eval,ZFSet.rank_pair,Nat.cast_one,← Order.succ_eq_add_one]
    exact max_le (Order.succ_le_succ (h i)) (Order.succ_le_succ (h j))
  | comp g h hg hh =>
    obtain ⟨d,hd⟩ := hg
    choose k hk using hh
    let m := Finset.univ.sup k
    refine ⟨m+d,fun α x hx => ?_⟩
    have bound (j) : ((h j).eval x).rank ≤ α + m := (hk j α x hx).trans <|
      add_le_add_left (by exact_mod_cast Finset.le_sup (f := k) (Finset.mem_univ j)) _
    simpa [Nat.cast_add,add_assoc,Rud.eval] using hd (α+m) _ bound
  | union g hg =>
    obtain ⟨d,hd⟩ := hg
    refine ⟨d,fun α x hx => ZFSet.rank_le_iff.2 fun y hy => ?_⟩
    obtain ⟨s,hs,hy⟩ := ZFSet.mem_sUnion.1 hy
    obtain ⟨z,rfl⟩ := ZFSet.mem_range.1 hs
    exact (ZFSet.rank_lt_of_mem hy).trans_le (hd α (Fin.cons z.1 (Fin.tail x))
      (Fin.forall_fin_succ.2 ⟨(ZFSet.rank_lt_of_mem z.2).le.trans (hx 0),fun i => hx i.succ⟩))

theorem rank_lt_rud {a x : ZFSet.{u}} (hx : x ∈ rud a) : x.rank < a.rank + ω := by
  let A : Set ZFSet.{u} := {z | ∃ n : ℕ, z.rank ≤ a.rank + n}
  have h : Closed A := by
    intro n g v hv
    choose k hk using hv
    let m := Finset.univ.sup k
    obtain ⟨d,hd⟩ := g.rank_bound
    refine ⟨m+d,?_⟩
    have bound (i) : (v i).rank ≤ a.rank + m := (hk i).trans <| add_le_add_left
      (by exact_mod_cast Finset.le_sup (f := k) (Finset.mem_univ i)) _
    simpa only [Nat.cast_add,add_assoc] using hd (a.rank+m) v bound
  have hin : (insert a a : ZFSet).toSet ⊆ A := by
    intro z hz
    obtain rfl | hz' := ZFSet.mem_insert_iff.1 hz
    · exact ⟨0,by simp⟩
    · exact ⟨0,by simpa only [Nat.cast_zero,add_zero] using (ZFSet.rank_lt_of_mem hz').le⟩
  obtain ⟨n,hn⟩ := closure_least h hin hx
  exact hn.trans_lt (add_lt_add_left (Ordinal.nat_lt_omega0 n) _)

theorem rank_level_le (α : Ordinal.{u}) : (level α).rank ≤ ω * α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    apply ZFSet.rank_le_iff.2
    intro x hx
    obtain ⟨β,hβ,hy⟩ := mem_level.1 hx
    calc
      x.rank < (level β).rank + ω := rank_lt_rud hy
      _ ≤ ω * β + ω := add_le_add_right (ih β hβ) _
      _ = ω * Order.succ β := (Ordinal.mul_succ ..).symm
      _ ≤ ω * α := mul_le_mul_left' (Order.succ_le_iff.2 hβ) _

private theorem closed_insert_self {A : Set ZFSet.{u}} (c : Closed A) {x : ZFSet.{u}} (hx : x ∈ A) :
    insert x x ∈ A := by
  have pair {s t : ZFSet.{u}} (hs : s ∈ A) (ht : t ∈ A) : ({s,t} : ZFSet) ∈ A := by
    apply c (Rud.pair (0 : Fin 2) 1) ![s,t]
    intro i; fin_cases i <;> assumption
  have hs : ({x} : ZFSet) ∈ A := by simpa using pair hx hx
  let y : ZFSet := {x,{x}}
  have hy : y ∈ A := pair hx hs
  have h := c (Rud.union (Rud.proj (0 : Fin 1))) (fun _ => y) (fun _ => hy)
  have eq : (Rud.union (Rud.proj (0 : Fin 1))).eval (fun _ => y) = insert x x := by
    apply ZFSet.ext
    intro z
    change z ∈ ZFSet.sUnion (ZFSet.range fun t : y.toSet => t.1) ↔ _
    have er : ZFSet.range (fun t : y.toSet => t.1) = y := by
      apply ZFSet.ext; intro t; rw [ZFSet.mem_range]
      exact ⟨fun ⟨x,he⟩ => he ▸ x.2,fun ht => ⟨⟨t,ht⟩,rfl⟩⟩
    rw [er,ZFSet.mem_sUnion,ZFSet.mem_insert_iff]
    constructor
    · rintro ⟨b,hb,hz⟩
      rcases ZFSet.mem_pair.1 hb with hbx | hbs
      · exact Or.inr (hbx ▸ hz)
      · exact Or.inl (ZFSet.mem_singleton.1 (hbs ▸ hz))
    · intro hz
      rcases hz with hz | hzx
      · exact ⟨{x},ZFSet.mem_pair.2 (Or.inr rfl),ZFSet.mem_singleton.2 hz⟩
      · exact ⟨x,ZFSet.mem_pair.2 (Or.inl rfl),hzx⟩
  exact eq ▸ h

private theorem succ_ordinal (α : Ordinal.{u}) : ordinal (Order.succ α) = insert (ordinal α) (ordinal α) := by
  apply ZFSet.ext; intro x
  rw [ZFSet.mem_insert_iff,mem_ordinal,mem_ordinal]
  constructor
  · rintro ⟨β,hβ,rfl⟩
    rcases (Order.lt_succ_iff.1 hβ).lt_or_eq with hlt | rfl
    · exact Or.inr ⟨β,hlt,rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨β,hβ,rfl⟩)
    · exact ⟨α,Order.lt_succ _,rfl⟩
    · exact ⟨β,hβ.trans (Order.lt_succ _),rfl⟩

/-- The ordinals in J_α are precisely the ordinals below ω · α. -/
theorem ordinal_mem_level (α β : Ordinal.{u}) : ordinal β ∈ level α ↔ β < ω * α := by
  refine ⟨fun h => by simpa only [rank_ordinal] using (ZFSet.rank_lt_of_mem h).trans_le (rank_level_le α),?_⟩
  induction α using WellFoundedLT.induction generalizing β with
  | ind α ih =>
    intro hβ
    let γ := β / ω
    have hγ : γ < α := (Ordinal.div_lt Ordinal.omega0_ne_zero).2 hβ
    have h0 : ordinal (ω*γ) ∈ rud (level γ) := by
      apply Def_subset_rud
      refine Constructible.mem_Def.2 ⟨?_,0,ordinalF (Sum.inl ()),Fin.elim0,?_⟩
      · intro z hz
        obtain ⟨δ,hδ,rfl⟩ := mem_ordinal.1 hz
        exact ih γ hγ δ hδ
      · intro z
        have ht : Transitive (level γ).toSet := fun {_ _} hs hy => level_transitive γ _ hs hy
        rw [realize_ordinalF ht]
        change z.1 ∈ ordinal (ω * γ) ↔ z.1.IsOrdinal
        exact ⟨(ordinal_isOrdinal _).mem,fun h =>
          mem_ordinal.2 ⟨z.1.rank,(ZFSet.rank_lt_of_mem z.2).trans_le (rank_level_le γ),ordinal_rank_eq h⟩⟩
    have hn (n : ℕ) : ordinal (ω*γ+n) ∈ rud (level γ) := by
      induction n with
      | zero => simpa using h0
      | succ n h =>
        rw [Nat.cast_succ,← add_assoc,← Order.succ_eq_add_one,succ_ordinal]
        exact closed_insert_self (closure_closed _) h
    obtain ⟨n,he⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt β Ordinal.omega0_ne_zero)
    have eq : ω*γ+n = β := he ▸ Ordinal.div_add_mod β ω
    exact mem_level.2 ⟨γ,hγ,eq ▸ hn n⟩

@[simp] theorem rank_level (α : Ordinal.{u}) : (level α).rank = ω * α := by
  refine (rank_level_le α).antisymm (le_of_forall_lt fun β hβ => ?_)
  simpa only [rank_ordinal] using ZFSet.rank_lt_of_mem ((ordinal_mem_level α β).2 hβ)

end
end Square.Jensen
