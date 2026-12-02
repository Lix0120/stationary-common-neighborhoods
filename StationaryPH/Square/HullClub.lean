import StationaryPH.Square.HullTower
import StationaryPH.Square.Walks

namespace Square.Jensen.Hull
open Set FirstOrder Forcing Forcing.SetFormula
open Constructible (ordinal)
universe u
noncomputable section

theorem exists_stop {α β : Ordinal.{u}} {T : Finset ZFSet.{u}} (hα : α < β) (hT : (T : Set _) ⊆ (level β).toSet)
    (bounded : BoundedHulls β α) :
    ∃ η : Ordinal.{u}, Order.IsSuccLimit η ∧ point β α T η = α ∧ ∀ i < η, point β α T i < α := by
  classical
  let f := point β α (T : Set _)
  have le (i) : f i ≤ α := (point_eq β α T i).le.trans (cut_le _ _)
  have ex : ∃ i, f i = α := by
    by_contra! no
    have st : StrictMono f := fun _ _ h => point_lt hα.le hT h (lt_of_le_of_ne (le _) (no _))
    exact no α (le_antisymm (le α) (st.id_le α))
  let η := wellFounded_lt.min {i | f i = α} ex
  have e : f η = α := wellFounded_lt.min_mem _ ex
  have lt {i} (hi : i < η) : f i < α := lt_of_le_of_ne (le _) (fun k => wellFounded_lt.not_lt_min _ ex k hi)
  refine ⟨η,Ordinal.isLimit_iff.2 ⟨?_,Order.isSuccPrelimit_iff_succ_lt.2 ?_⟩,e,fun _ h => lt h⟩
  · intro e0
    have H := bounded.finite hT ((Ordinal.zero_le α).trans_lt hα)
    rw [← stage_zero,← point_eq] at H
    exact H.ne ((congrArg f e0.symm).trans e)
  · intro i hi
    apply lt_of_le_of_ne (Order.succ_le_iff.2 hi)
    intro es
    have ht : ((insert (ordinal (f i)) T : Finset _) : Set _) ⊆ (level β).toSet := by
      rw [Finset.coe_insert]
      exact insert_subset (ordinal_mem_of_lt ((lt hi).trans hα)) hT
    have H := bounded.finite ht ((Ordinal.zero_le α).trans_lt hα)
    rw [Finset.coe_insert,← stage_succ hα.le hT (lt hi),← point_eq] at H
    exact H.ne ((congrArg f es).trans e)

/-- Jensen's row on Q. -/
def row (β α : Ordinal.{u}) (T : Set ZFSet.{u}) : Set Ordinal.{u} :=
  {δ | δ < α ∧ ∃ i, point β α T i = δ}

theorem row_cofinal {α β : Ordinal.{u}} {T : Finset ZFSet.{u}} (hα : α < β) (hT : (T : Set _) ⊆ (level β).toSet)
    (bounded : BoundedHulls β α) :
    ∀ ξ < α, ∃ δ ∈ row β α T, ξ < δ := by
  obtain ⟨η,lim,e,h⟩ := exists_stop hα hT bounded
  rw [point_limit hα.le hT lim] at e
  intro ξ lt
  obtain ⟨i,hi⟩ := Ordinal.lt_iSup_iff.1 (e.symm ▸ lt)
  exact ⟨point β α T i.1,⟨h i.1 i.2,i.1,rfl⟩,hi⟩

theorem acc_index {α β δ : Ordinal.{u}} {T : Set ZFSet.{u}} (hα : α ≤ β) (hT : T ⊆ (level β).toSet)
    (acc : Square.Acc (row β α T) δ) (upper : ∃ k, δ ≤ point β α T k) :
    ∃ θ : Ordinal.{u}, Order.IsSuccLimit θ ∧ point β α T θ = δ ∧ ∀ i < θ, point β α T i < δ := by
  let f := point β α T
  let U : Set Ordinal.{u} := {i | δ ≤ f i}
  let θ := wellFounded_lt.min U upper
  have ge : δ ≤ f θ := wellFounded_lt.min_mem U upper
  have lt (i) (hi : i < θ) : f i < δ := lt_of_not_ge (fun h => wellFounded_lt.not_lt_min U upper h hi)
  have lim : Order.IsSuccLimit θ := Ordinal.isLimit_iff.2 ⟨fun eq => by
    obtain ⟨_,hle⟩ := acc.1
    obtain ⟨_,⟨_,k,hk⟩,_,hy⟩ := acc.2 _ hle
    exact not_le_of_gt hy (hk ▸ ge.trans (point_mono hα hT (eq ▸ Ordinal.zero_le k))),
    Order.isSuccPrelimit_iff_succ_lt.2 (fun i hi => lt_of_le_of_ne (Order.succ_le_iff.2 hi) (fun eq => by
      obtain ⟨_,⟨_,k,hk⟩,hgt,hy⟩ := acc.2 _ (lt i hi)
      have ik : i < k := lt_of_not_ge (fun h => not_le_of_gt hgt (hk ▸ point_mono hα hT h))
      exact not_le_of_gt hy (hk ▸ ge.trans (point_mono hα hT (eq ▸ Order.succ_le_iff.2 ik)))))⟩
  refine ⟨θ,lim,le_antisymm ?_ ge,lt⟩
  rw [point_limit hα hT lim]
  exact Ordinal.iSup_le fun i => (lt i.1 i.2).le

theorem row_closed {α β δ : Ordinal.{u}} {T : Finset ZFSet.{u}} (hα : α < β) (hT : (T : Set _) ⊆ (level β).toSet)
    (bounded : BoundedHulls β α) (lt : δ < α) (acc : Square.Acc (row β α T) δ) : δ ∈ row β α T := by
  obtain ⟨θ,_,eq,_⟩ := exists_stop hα hT bounded
  obtain ⟨i,_,e,_⟩ := acc_index hα.le hT acc ⟨θ,lt.le.trans eq.ge⟩
  exact ⟨lt,i,e⟩

end
end Square.Jensen.Hull
