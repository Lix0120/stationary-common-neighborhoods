import StationaryPH.Square.Hierarchy
import StationaryPH.Square.WitnessStage

namespace Square.Jensen
open Set Forcing Forcing.SetFormula FirstOrder
open Constructible (ordinal)
universe u
noncomputable section

/-- Gödel's hierarchy in the rudimentary presentation of definability. -/
def godel : Hierarchy.{u} where
  next a x := x ⊆ a ∧ x ∈ rud a
  formula x a := isSubset x a ⊓ memRudF.{u} x a
  realize_formula {_} hw closed {_} ρ x a := by
    simp only [Language.Formula.realize_inf,realize_isSubset hw,realize_memRudF hw closed]
  next_mem {_} hw closed {_ _} ha h := closure_least closed (a := Insert.insert _ _) (fun _ hh =>
    (ZFSet.mem_insert_iff.1 hh).elim (fun e => e ▸ ha) (hw ha)) h.2
  level := Constructible.level
  mem_iff := Constructible.mem_level.trans (exists_congr fun β => and_congr_right fun _h =>
    mem_Def_iff_rud (Constructible.level_transitive β))

/-- Lα ⊆ Jα, and Lα and its hierarchy graph are in J_(α+1). -/
theorem godel_level_mem (α : Ordinal.{u}) :
    Constructible.level α ⊆ level α ∧ godel.levelGraph α ∈ level (Order.succ α) ∧
      Constructible.level α ∈ level (Order.succ α) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    let W := (level α).toSet
    have tr : Transitive W := transitive_level α
    have closed : Closed W := level_closed α
    have old {β} (hβ : β < α) : godel.levelGraph β ∈ W ∧ Constructible.level β ∈ W :=
      ⟨level_mono (Order.succ_le_iff.2 hβ) (ih β hβ).2.1,level_mono (Order.succ_le_iff.2 hβ) (ih β hβ).2.2⟩
    have sub : Constructible.level α ⊆ level α := by
      intro x hx
      obtain ⟨β,hβ,hd⟩ := Constructible.mem_level.1 hx
      exact godel.next_mem tr closed (old hβ).2 ((mem_Def_iff_rud (Constructible.level_transitive β)).1 hd)
    have hg (i : Iio α) : godel.levelGraph i.1 ∈ W := (old i.2).1
    have hj (i : Iio α) : levelGraph i.1 ∈ W :=
      level_mono (Order.succ_le_iff.2 i.2) (levelGraph_mem _)
    have state {ι : Type} (ρ : ι → W) (z : ι) :
        (exSets (fun l i => ordinalF i ⊓ ((exSets fun m d => levelF.{u} (m i) d) ⊓
          (exSets fun m Y => godel.levelF (m i) Y ⊓ (isSubset (m (l z)) Y ⊓ memRudF.{u} (m (l z)) Y)) ))).Realize ρ ↔
          (ρ z).1 ∈ Constructible.level α := by
      simp only [realize_exSets,Language.Formula.realize_inf,realize_ordinalF tr,realize_isSubset tr,realize_memRudF tr closed,
        extend,Sum.elim_inl,Sum.elim_inr,Constructible.mem_level]
      constructor
      · rintro ⟨i,ho,⟨d,hd⟩,Y,hy,hsub,hm⟩
        have oi := (Constructible.ordinal_rank_eq ho).symm
        have ed : d.1 = level i.1.rank := eq_level_of_realize tr closed _ oi hd
        have eY : Y.1 = Constructible.level i.1.rank := godel.eq_level_of_realize tr closed _ oi hy
        exact ⟨i.1.rank,level_mem_level_iff.1 (ed ▸ d.2),(mem_Def_iff_rud (Constructible.level_transitive _)).2 (eY ▸ ⟨hsub,hm⟩)⟩
      · rintro ⟨β,hβ,hd⟩
        let i : W := ⟨ordinal β,ordinal_mem_of_lt hβ⟩
        let d : W := ⟨level β,level_mem_level hβ⟩
        let Y : W := ⟨Constructible.level β,(old hβ).2⟩
        exact ⟨i,Constructible.ordinal_isOrdinal _,⟨d,realize_levelF_of_graph tr closed _ rfl (hj ⟨β,hβ⟩) rfl⟩,
          Y,godel.realize_levelF_of_graph tr closed _ rfl (hg ⟨β,hβ⟩) rfl,(mem_Def_iff_rud (Constructible.level_transitive β)).1 hd⟩
    refine ⟨sub,?_,?_⟩
    · let φ : Fml (Unit ⊕ Empty) := exSets fun l i => exSets fun m y =>
        ordinalF (m i) ⊓ ((exSets fun n d => levelF.{u} (n (m i)) d) ⊓
          (isPair (m (l (Sum.inl ()))) (m i) y ⊓ godel.levelF (m i) y))
      rw [level_succ]
      apply Def_subset_rud
      apply Constructible.definable_subset _ φ Empty.elim
      · intro z
        simp only [φ,realize_exSets,Language.Formula.realize_inf,realize_ordinalF tr,realize_isPair tr,
          extend,Sum.elim_inl,Sum.elim_inr,Hierarchy.levelGraph,ZFSet.mem_range]
        constructor
        · rintro ⟨⟨β,hβ⟩,he⟩
          let i : W := ⟨ordinal β,ordinal_mem_of_lt hβ⟩
          let d : W := ⟨level β,level_mem_level hβ⟩
          let Y : W := ⟨Constructible.level β,(old hβ).2⟩
          exact ⟨i,Y,Constructible.ordinal_isOrdinal _,⟨d,realize_levelF_of_graph tr closed _ rfl (hj ⟨β,hβ⟩) rfl⟩,
            he.symm,godel.realize_levelF_of_graph tr closed _ rfl (hg ⟨β,hβ⟩) rfl⟩
        · rintro ⟨i,y,ho,⟨d,hd⟩,he,hy⟩
          have oi := (Constructible.ordinal_rank_eq ho).symm
          have ed : d.1 = level i.1.rank := eq_level_of_realize tr closed _ oi hd
          have ey := godel.eq_level_of_realize tr closed _ oi hy
          exact ⟨⟨i.1.rank,level_mem_level_iff.1 (ed ▸ d.2)⟩,(congrArg₂ ZFSet.pair oi.symm ey.symm).trans he.symm⟩
      · intro z hz
        obtain ⟨β,rfl⟩ := ZFSet.mem_range.1 hz
        exact closed.pairCode (ordinal_mem_of_lt β.2) (old β.2).2
    · rw [level_succ]
      apply Def_subset_rud
      exact Constructible.definable_subset sub _ Empty.elim (fun z => (state (Sum.elim (fun _ : Unit => z) Empty.elim) (Sum.inl ())).symm)

/-- The union of Jensen's hierarchy is Gödel's constructible universe. -/
theorem universeJ_eq_universeL : {x : ZFSet.{u} | ∃ α : Ordinal.{u}, x ∈ level α} = Constructible.universeL := by
  ext x
  exact ⟨fun ⟨α,h⟩ => Constructible.universeL_transitive (level_mem_universeL α) h,
    fun ⟨α,h⟩ => ⟨α,(godel_level_mem α).1 h⟩⟩

end
end Square.Jensen
