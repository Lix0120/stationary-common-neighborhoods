import StationaryPH.Forcing.ElementaryChoice
import Mathlib.SetTheory.ZFC.Rank

namespace Square.Constructible
open Set FirstOrder Forcing Forcing.SetFormula
universe u
noncomputable section

/-- The subsets of a definable over (a,∈) with finitely many parameters from a. -/
def Def (a : ZFSet.{u}) : ZFSet.{u} := a.powerset.sep fun b =>
  ∃ (n : ℕ) (φ : Fml (Unit ⊕ Fin n)) (p : Fin n → a.toSet),
    ∀ x : a.toSet, x.1 ∈ b ↔ φ.Realize (Sum.elim (fun _ => x) p)

theorem mem_Def {a b : ZFSet.{u}} : b ∈ Def a ↔ b ⊆ a ∧
    ∃ (n : ℕ) (φ : Fml (Unit ⊕ Fin n)) (p : Fin n → a.toSet),
      ∀ x : a.toSet, x.1 ∈ b ↔ φ.Realize (Sum.elim (fun _ => x) p) := by
  rw [Def,ZFSet.mem_sep,ZFSet.mem_powerset]

/-- Gödel's constructible hierarchy, L_α = ⋃_{β<α} Def(L_β). -/
def level (α : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sUnion (ZFSet.range fun β : Iio α => Def (level β.1))
termination_by α
decreasing_by exact β.2

theorem mem_level {x : ZFSet.{u}} {α : Ordinal.{u}} :
    x ∈ level α ↔ ∃ β < α, x ∈ Def (level β) := by
  rw [level,ZFSet.mem_sUnion]
  simp only [ZFSet.mem_range]
  exact ⟨fun ⟨_,⟨⟨β,hβ⟩,rfl⟩,hx⟩ => ⟨β,hβ,hx⟩,fun ⟨β,hβ,hx⟩ => ⟨_,⟨⟨β,hβ⟩,rfl⟩,hx⟩⟩

theorem level_mono {α β : Ordinal.{u}} (h : α ≤ β) : level α ⊆ level β := by
  intro x hx
  obtain ⟨γ,hγ,hy⟩ := mem_level.1 hx
  exact mem_level.2 ⟨γ,hγ.trans_le h,hy⟩

theorem level_transitive (α : Ordinal.{u}) : (level α).IsTransitive := by
  intro y hy x hx
  obtain ⟨β,hβ,hb⟩ := mem_level.1 hy
  exact level_mono hβ.le (mem_Def.1 hb |>.1 hx)

theorem subset_Def {a : ZFSet.{u}} (ha : a.IsTransitive) : a ⊆ Def a := by
  intro x hx
  refine mem_Def.2 ⟨fun _ h => ha _ hx h,1,isMem (Sum.inl ()) (Sum.inr 0),fun _ => ⟨x,hx⟩,?_⟩
  intro y
  rw [realize_isMem]; rfl

theorem self_mem_Def (a : ZFSet.{u}) : a ∈ Def a := by
  refine mem_Def.2 ⟨fun _ h => h,0,isEq (Sum.inl ()) (Sum.inl ()),Fin.elim0,?_⟩
  intro x
  exact ⟨fun _ => (realize_isEq _ _ _).2 rfl,fun _ => x.2⟩

@[simp] theorem level_zero : level (0 : Ordinal.{u}) = ∅ := by
  ext x
  simp [mem_level]

@[simp] theorem level_succ (α : Ordinal.{u}) : level (Order.succ α) = Def (level α) := by
  apply ZFSet.ext; intro x
  refine ⟨?_,fun h => mem_level.2 ⟨α,Order.lt_succ _,h⟩⟩
  intro h
  obtain ⟨β,hβ,hDef⟩ := mem_level.1 h
  rcases (Order.lt_succ_iff.1 hβ).lt_or_eq with hlt | rfl
  · exact subset_Def (level_transitive α) (mem_level.2 ⟨β,hlt,hDef⟩)
  · exact hDef

theorem rank_lt {x : ZFSet.{u}} {α : Ordinal.{u}} (hx : x ∈ level α) : x.rank < α := by
  induction α using WellFoundedLT.induction generalizing x with
  | ind α ih =>
    obtain ⟨β,hβ,h⟩ := mem_level.1 hx
    apply lt_of_le_of_lt _ hβ
    exact ZFSet.rank_le_iff.2 fun _ hy => ih β hβ ((mem_Def.1 h).1 hy)

/-- The von Neumann ordinal of order type α. -/
def ordinal (α : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.range fun β : Iio α => ordinal β.1
termination_by α
decreasing_by exact β.2

theorem mem_ordinal {α : Ordinal.{u}} {x : ZFSet.{u}} :
    x ∈ ordinal α ↔ ∃ β < α, ordinal β = x := by
  rw [ordinal,ZFSet.mem_range]
  exact ⟨fun ⟨⟨β,hβ⟩,he⟩ => ⟨β,hβ,he⟩,fun ⟨β,hβ,he⟩ => ⟨⟨β,hβ⟩,he⟩⟩

theorem ordinal_isOrdinal (α : Ordinal.{u}) : (ordinal α).IsOrdinal := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    apply ZFSet.isOrdinal_iff_forall_mem_isOrdinal.2
    constructor
    · intro y hy z hz
      obtain ⟨β,hβ,rfl⟩ := mem_ordinal.1 hy
      obtain ⟨γ,hγ,rfl⟩ := mem_ordinal.1 hz
      exact mem_ordinal.2 ⟨γ,hγ.trans hβ,rfl⟩
    · intro y hy
      obtain ⟨β,hβ,rfl⟩ := mem_ordinal.1 hy
      exact ih β hβ

@[simp] theorem rank_ordinal (α : Ordinal.{u}) : (ordinal α).rank = α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    apply le_antisymm
    · apply ZFSet.rank_le_iff.2
      intro y hy
      obtain ⟨β,hβ,rfl⟩ := mem_ordinal.1 hy
      simpa only [ih β hβ] using hβ
    · apply le_of_forall_lt
      intro β hβ
      have h := ZFSet.rank_lt_of_mem (mem_ordinal.2 ⟨β,hβ,rfl⟩ : ordinal β ∈ ordinal α)
      simpa only [ih β hβ] using h

theorem ordinal_rank_eq {x : ZFSet.{u}} (hx : x.IsOrdinal) : ordinal x.rank = x := by
  rcases (ordinal_isOrdinal x.rank).mem_trichotomous hx with h | h | h
  · exact False.elim (by simpa only [rank_ordinal,lt_self_iff_false] using ZFSet.rank_lt_of_mem h)
  · exact h
  · exact False.elim (by simpa only [rank_ordinal,lt_self_iff_false] using ZFSet.rank_lt_of_mem h)

theorem ordinal_mem_Def (α : Ordinal.{u}) : ordinal α ∈ Def (level α) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    refine mem_Def.2 ⟨?_,0,ordinalF (Sum.inl ()),Fin.elim0,?_⟩
    · intro y hy
      obtain ⟨β,hβ,rfl⟩ := mem_ordinal.1 hy
      exact mem_level.2 ⟨β,hβ,ih β hβ⟩
    · intro y
      have ht : Transitive (level α).toSet := fun {_ _} h => fun hx => level_transitive α _ h hx
      rw [realize_ordinalF ht]
      change y.1 ∈ ordinal α ↔ y.1.IsOrdinal
      exact ⟨(ordinal_isOrdinal α).mem,fun h => mem_ordinal.2 ⟨y.1.rank,rank_lt y.2,ordinal_rank_eq h⟩⟩

/-- L_α ∩ Ord = α. -/
theorem ordinal_mem_level {α β : Ordinal.{u}} : ordinal β ∈ level α ↔ β < α := by
  exact ⟨fun h => by simpa only [rank_ordinal] using rank_lt h,
    fun h => mem_level.2 ⟨β,h,ordinal_mem_Def β⟩⟩

/-- The constructible universe. -/
def universeL : Set ZFSet.{u} := {x | ∃ α, x ∈ level α}

theorem universeL_transitive : Transitive universeL.{u} :=
  fun {_ _} ⟨α,h⟩ hy => ⟨α,level_transitive α _ h hy⟩

theorem ordinal_mem_universeL (α : Ordinal.{u}) : ordinal α ∈ universeL :=
  ⟨Order.succ α,ordinal_mem_level.2 (Order.lt_succ α)⟩

end
end Square.Constructible
