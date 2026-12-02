import StationaryPH.Square.GodelClosure
open scoped Ordinal

namespace Square.Jensen
open Set FirstOrder Forcing Forcing.SetFormula
open Constructible (ordinal)
universe u
noncomputable section

/-- Jα ⊆ L_(ω·α), and Jα and its hierarchy graph are in L_(ω·α+1). -/
theorem level_mem_godel (α : Ordinal.{u}) : level α ⊆ Constructible.level (ω * α) ∧
    levelGraph α ∈ Constructible.level (Order.succ (ω * α)) ∧
    level α ∈ Constructible.level (Order.succ (ω * α)) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    let W := (Constructible.level (ω * α)).toSet
    have tr : Transitive W := fun {_ _} h hz => Constructible.level_transitive _ _ h hz
    have closed : Closed W := godel_closed_omega_mul α
    have old {β} (hβ : β < α) : levelGraph β ∈ W ∧ level β ∈ W := by
      have h := Order.succ_le_iff.2 ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono hβ)
      exact ⟨Constructible.level_mono h (ih β hβ).2.1,Constructible.level_mono h (ih β hβ).2.2⟩
    have idx {β : Ordinal.{u}} (hβ : β < α) : ordinal β ∈ W := by
      apply Constructible.ordinal_mem_level.2
      exact hβ.trans_le (by simpa only [one_mul] using mul_le_mul_right' (Order.one_le_iff_pos.2 Ordinal.omega0_pos) α)
    have bound {i d : W} (e : d.1 = level i.1.rank) : i.1.rank < α := by
      have h := Constructible.rank_lt (show d.1 ∈ Constructible.level (ω * α) from d.2)
      rw [e,rank_level] at h
      exact (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono.lt_iff_lt.1 h
    have mem {y x : ZFSet.{u}} (hy : y ∈ W) (hx : x ∈ rud y) : x ∈ W := closure_least closed
      (a := Insert.insert y y) (fun _ h => (ZFSet.mem_insert_iff.1 h).elim (fun e => e ▸ hy) (tr hy)) hx
    have sub : level α ⊆ Constructible.level (ω * α) := by
      intro x hx
      obtain ⟨β,hβ,h⟩ := mem_level.1 hx
      exact mem (old hβ).2 h
    refine ⟨sub,?_,?_⟩
    · let φ : Fml (Unit ⊕ Empty) := exSets fun l i => exSets fun m y =>
        ordinalF (m i) ⊓ (isPair (m (l (Sum.inl ()))) (m i) y ⊓ levelF.{u} (m i) y)
      rw [Constructible.level_succ]
      apply Constructible.definable_subset _ φ Empty.elim
      · intro z
        simp only [φ,realize_exSets,Language.Formula.realize_inf,realize_ordinalF tr,realize_isPair tr,
          extend,Sum.elim_inl,Sum.elim_inr,levelGraph,ZFSet.mem_range]
        constructor
        · rintro ⟨β,h⟩
          let i : W := ⟨ordinal β.1,idx β.2⟩
          let Y : W := ⟨level β.1,(old β.2).2⟩
          exact ⟨i,Y,Constructible.ordinal_isOrdinal _,h.symm,
            realize_levelF_of_graph tr closed _ rfl (old β.2).1 rfl⟩
        · rintro ⟨i,Y,ho,he,hy⟩
          have oi := (Constructible.ordinal_rank_eq ho).symm
          have eY := eq_level_of_realize tr closed _ oi hy
          exact ⟨⟨i.1.rank,bound eY⟩,(congrArg₂ ZFSet.pair oi.symm eY.symm).trans he.symm⟩
      · intro z hz
        obtain ⟨β,rfl⟩ := ZFSet.mem_range.1 hz
        exact closed.pairCode (idx β.2) (old β.2).2
    · let φ : Fml (Unit ⊕ Empty) := exSets fun l i => exSets fun m y =>
        ordinalF (m i) ⊓ (levelF.{u} (m i) y ⊓ memRudF.{u} (m (l (Sum.inl ()))) y)
      rw [Constructible.level_succ]
      apply Constructible.definable_subset sub φ Empty.elim
      intro z
      simp only [φ,realize_exSets,Language.Formula.realize_inf,realize_ordinalF tr,realize_memRudF tr closed,
        extend,Sum.elim_inl,Sum.elim_inr,mem_level]
      constructor
      · rintro ⟨β,hβ,h⟩
        let i : W := ⟨ordinal β,idx hβ⟩
        let Y : W := ⟨level β,(old hβ).2⟩
        exact ⟨i,Y,Constructible.ordinal_isOrdinal _,realize_levelF_of_graph tr closed _ rfl (old hβ).1 rfl,h⟩
      · rintro ⟨i,Y,ho,hy,h⟩
        have oi := (Constructible.ordinal_rank_eq ho).symm
        have eY := eq_level_of_realize tr closed _ oi hy
        exact ⟨i.1.rank,bound eY,eY ▸ h⟩

theorem level_eq_godel {α : Ordinal.{u}} (h : ω * α = α) : level α = Constructible.level α :=
  ZFSet.ext (fun _ => ⟨fun hx => h ▸ (level_mem_godel α).1 hx,fun hx => (godel_level_mem α).1 hx⟩)

theorem level_eq_godel_ord {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 < κ) :
    level κ.ord = Constructible.level κ.ord := by
  apply level_eq_godel
  apply Ordinal.op_eq_self_of_principal _ (Ordinal.isNormal_mul_right Ordinal.omega0_pos)
    (Ordinal.principal_mul_ord hκ.le) (Cardinal.isLimit_ord hκ.le)
  simpa only [Cardinal.ord_aleph0] using Cardinal.ord_lt_ord.2 hκ

end
end Square.Jensen
