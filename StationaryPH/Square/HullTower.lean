import StationaryPH.Square.HullChains

namespace Square.Jensen.Hull
open Set FirstOrder Forcing Forcing.SetFormula
open Constructible (ordinal)
universe u
noncomputable section

theorem elementary_union {β θ : Ordinal.{u}} (lt : 0 < θ) (X : Ordinal.{u} → Set ZFSet.{u}) (el : ∀ i < θ, Elementary β (X i))
    (mono : Monotone X) : Elementary β {x | ∃ i < θ, x ∈ X i} := by
  apply elementary_of_exists_mem {x | ∃ i < θ, x ∈ X i} (fun _ ⟨i,hi,hx⟩ => (el i hi).subset hx)
  intro n φ p hp ex
  choose i hi hm using hp
  let k := Finset.univ.sup i
  have hk : k < θ := (Finset.sup_lt_iff lt).2 (fun t _ => hi t)
  obtain ⟨x,hx,h⟩ := exists_mem (el k hk).definablyClosed φ p (fun t => mono (Finset.le_sup (f := i) (Finset.mem_univ t)) (hm t)) ex
  exact ⟨x,⟨k,hk,hx⟩,h⟩

/-- The ordinal parameters at the ν-th stage of Jensen's hull sequence.
All smaller ordinals enter with a parameter because the hull has an initial intersection with α. -/
def parameters (α : Ordinal.{u}) (T : Set ZFSet.{u}) (ν : Ordinal.{u}) (a : ∀ i < ν, Ordinal.{u}) :
    Set ZFSet.{u} := {x | x ∈ T ∨ ∃ i, ∃ hi : i < ν, ∃ ξ < α, ξ ≤ a i hi ∧ x = ordinal ξ}

def point (β α : Ordinal.{u}) (T : Set ZFSet.{u}) (ν : Ordinal.{u}) : Ordinal.{u} :=
  cut α (hull β α (parameters α T ν (fun i _ => point β α T i)))
termination_by ν

def stage (β α : Ordinal.{u}) (T : Set ZFSet.{u}) (ν : Ordinal.{u}) : Set ZFSet.{u} :=
  hull β α (parameters α T ν (fun i _ => point β α T i))

theorem point_eq (β α : Ordinal.{u}) (T : Set ZFSet.{u}) (ν : Ordinal.{u}) : point β α T ν = cut α (stage β α T ν) := by
  rw [point,stage]

theorem parameters_subset {β α ν : Ordinal.{u}} {T : Set ZFSet.{u}} (hα : α ≤ β) (hT : T ⊆ (level β).toSet)
    (v : ∀ i < ν, Ordinal.{u}) : parameters α T ν v ⊆ (level β).toSet :=
  fun _ h => h.elim (fun h => hT h) (fun ⟨_,_,_,lt,_,e⟩ => e.symm ▸ ordinal_mem_of_lt (lt.trans_le hα))

theorem stage_mono {β α : Ordinal.{u}} {T : Set ZFSet.{u}} (hα : α ≤ β) (hT : T ⊆ (level β).toSet) :
    Monotone (stage β α T) := by
  intro ν μ le
  exact hull_mono (parameters_subset hα hT _) (fun _ h => h.elim Or.inl (fun ⟨i,hi,ξ,lt,h,e⟩ =>
    Or.inr ⟨i,hi.trans_le le,ξ,lt,h,e⟩))

theorem point_mono {β α : Ordinal.{u}} {T : Set ZFSet.{u}} (hα : α ≤ β) (hT : T ⊆ (level β).toSet) :
    Monotone (point β α T) := fun i k h => by rw [point_eq,point_eq]; exact cut_mono (stage_mono hα hT h)

theorem point_lt {β α : Ordinal.{u}} {T : Set ZFSet.{u}} (hα : α ≤ β) (hT : T ⊆ (level β).toSet)
    {ν μ : Ordinal.{u}} (lt : ν < μ) (hν : point β α T ν < α) : point β α T ν < point β α T μ := by
  rw [point_eq β α T μ]
  exact lt_cut hν (subset_hull α (parameters_subset hα hT _) (Or.inr ⟨ν,lt,_,hν,le_rfl,rfl⟩))

theorem stage_zero (β α : Ordinal.{u}) (T : Set ZFSet.{u}) : stage β α T 0 = hull β α T := by
  unfold stage
  apply congrArg (hull β α); ext x
  exact ⟨fun h => h.elim id (fun ⟨_,h,_⟩ => (Ordinal.not_lt_zero _ h).elim),Or.inl⟩

theorem stage_succ {β α : Ordinal.{u}} {T : Set ZFSet.{u}} (hα : α ≤ β) (hT : T ⊆ (level β).toSet)
    {ν : Ordinal.{u}} (hν : point β α T ν < α) : stage β α T (Order.succ ν) = hull β α (insert (ordinal (point β α T ν)) T) := by
  let a := point β α T ν
  let Y := hull β α (insert (ordinal a) T)
  have hp : insert (ordinal a) T ⊆ (level β).toSet := insert_subset (ordinal_mem_of_lt (hν.trans_le hα)) hT
  have ha : ordinal a ∈ Y := subset_hull α hp (mem_insert _ _)
  refine Set.Subset.antisymm (hull_least (hull_elementary _ _ _) ?_ (hull_initial _ _ _))
    (hull_mono (parameters_subset hα hT _) ?_)
  · intro x hx
    rcases hx with h | ⟨i,hi,ξ,hξ,le,rfl⟩
    · exact subset_hull α hp (mem_insert_of_mem _ h)
    · exact (lt_or_eq_of_le (le.trans (point_mono hα hT (Order.lt_succ_iff.1 hi)))).elim
        (fun lt => hull_initial β α _ a hν ha ξ lt) (fun e => e.symm ▸ ha)
  · intro x hx
    exact (mem_insert_iff.1 hx).elim (fun e => Or.inr ⟨ν,Order.lt_succ _,a,hν,le_rfl,e⟩) Or.inl

theorem stage_limit {β α : Ordinal.{u}} {T : Set ZFSet.{u}} (hα : α ≤ β) (hT : T ⊆ (level β).toSet)
    {θ : Ordinal.{u}} (hθ : Order.IsSuccLimit θ) : stage β α T θ = {x | ∃ i < θ, x ∈ stage β α T i} := by
  let X := stage β α T
  let U : Set ZFSet.{u} := {x | ∃ i < θ, x ∈ X i}
  have el : Elementary β U := elementary_union hθ.bot_lt X (fun i _ => hull_elementary _ _ _) (stage_mono hα hT)
  refine Set.Subset.antisymm (hull_least el ?_ ?_) (fun _ ⟨i,hi,h⟩ => stage_mono hα hT hi.le h)
  · intro x hx
    rcases hx with h | ⟨i,hi,ξ,hξ,le,e⟩
    · exact ⟨0,hθ.bot_lt,subset_hull α (parameters_subset hα hT _) (Or.inl h)⟩
    · exact ⟨Order.succ i,hθ.succ_lt hi,subset_hull α (parameters_subset hα hT _) (Or.inr ⟨i,Order.lt_succ _,ξ,hξ,le,e⟩)⟩
  · rintro ξ hξ ⟨i,hi,h⟩ η lt
    exact ⟨i,hi,hull_initial β α _ ξ hξ h η lt⟩

theorem point_limit {β α : Ordinal.{u}} {T : Set ZFSet.{u}} (hα : α ≤ β) (hT : T ⊆ (level β).toSet)
    {θ : Ordinal.{u}} (hθ : Order.IsSuccLimit θ) : point β α T θ = ⨆ i : Iio θ, point β α T i.1 := by
  apply le_antisymm _ (Ordinal.iSup_le (fun i => point_mono hα hT i.2.le))
  rw [point_eq,cut]
  apply Ordinal.iSup_le
  intro x
  obtain ⟨⟨ξ,hξ⟩,hx⟩ := x
  have hx : ordinal ξ ∈ stage β α T θ := hx
  rw [stage_limit hα hT hθ] at hx
  obtain ⟨i,hi,h⟩ := hx
  apply (Order.succ_le_iff.2 (lt_cut hξ h)).trans
  rw [← point_eq]
  exact Ordinal.le_iSup (fun i : Iio θ => point β α T i.1) ⟨i,hi⟩

end
end Square.Jensen.Hull
