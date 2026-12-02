import StationaryPH.Square.HullClub

namespace Square.Jensen.Hull
open Set FirstOrder Forcing Forcing.SetFormula
open Constructible (ordinal)
universe u
noncomputable section
variable {γ β δ α : Ordinal.{u}} (j : (level γ).toSet ↪ₑ[setLanguage] (level β).toSet)

theorem MapsOrdinal.cut_image (m : MapsOrdinal j δ α) (X : Set ZFSet.{u}) : cut α (image j X) = cut δ X := by
  apply le_antisymm (Ordinal.iSup_le (fun i => Order.succ_le_iff.2 ?_)) (Ordinal.iSup_le (fun i => Order.succ_le_iff.2 ?_))
  · obtain ⟨lt,h⟩ := (m.mem_image_ordinal j X i.1.2).1 i.2
    exact lt_cut lt h
  · have lt := i.1.2.trans_le (m.le j)
    exact lt_cut lt ((m.mem_image_ordinal j X lt).2 ⟨i.1.2,i.2⟩)

theorem MapsOrdinal.cut_preimage_le (m : MapsOrdinal j δ α) (Y : Set ZFSet.{u}) : cut δ (preimage j Y) ≤ cut α Y := by
  apply Ordinal.iSup_le
  intro i
  have h := (mem_preimage j (Y := Y) (mark (i.1.2.trans m.below))).1 i.2
  rw [m.fixes i.1.1 i.1.2] at h
  exact Order.succ_le_iff.2 (lt_cut (i.1.2.trans_le (m.le j)) h)

theorem MapsOrdinal.image_stage (m : MapsOrdinal j δ α) (T : Set ZFSet.{u}) (hT : T ⊆ (level γ).toSet)
    (ν : Ordinal.{u}) (previous : ∀ i < ν, point β α (image j T) i < δ) :
    image j (stage γ δ T ν) = stage β α (image j T) ν ∧ point γ δ T ν = point β α (image j T) ν := by
  induction ν using WellFoundedLT.induction with
  | ind ν ih =>
    let old := point γ δ T
    let new := point β α (image j T)
    have he {i} (hi : i < ν) : old i = new i := (ih i hi (fun k hk => previous k (hk.trans hi))).2
    let X := parameters δ T ν (fun i _ => old i)
    let Y := parameters α (image j T) ν (fun i _ => new i)
    have eq : image j X = Y := by
      ext y
      constructor
      · rintro ⟨x,hx,e⟩
        rcases hx with h | ⟨i,hi,ξ,hξ,le,hx⟩
        · exact Or.inl ⟨x,h,e⟩
        · have xeq : mark (hξ.trans m.below) = x := Subtype.ext hx.symm
          have jy : y = ordinal ξ := e.symm.trans ((congrArg (fun z => (j z).1) xeq.symm).trans (m.fixes _ hξ))
          exact Or.inr ⟨i,hi,ξ,hξ.trans_le (m.le j),le.trans (he hi).le,jy⟩
      · rintro (⟨x,h,e⟩ | ⟨i,hi,ξ,_,le,e⟩)
        · exact ⟨x,Or.inl h,e⟩
        · have lt := le.trans_lt (previous i hi)
          exact ⟨mark (lt.trans m.below),Or.inr ⟨i,hi,ξ,lt,le.trans (he hi).ge,rfl⟩,(m.fixes _ lt).trans e.symm⟩
    have hX : X ⊆ (level γ).toSet := parameters_subset m.below.le hT _
    have h : image j (stage γ δ T ν) = stage β α (image j T) ν := (m.image_hull j X hX).trans (congrArg (hull β α) eq)
    refine ⟨h,?_⟩
    rw [point_eq,point_eq,← h,m.cut_image j]

theorem MapsOrdinal.boundedHulls_of_limit (m : MapsOrdinal j δ α) {T : Set ZFSet.{u}} (hT : T ⊆ (level β).toSet)
    (hα : α ≤ β) {θ : Ordinal.{u}} (lim : Order.IsSuccLimit θ) (lt : ∀ i < θ, point β α T i < δ)
    (hr : ∀ x : (level γ).toSet, (j x).1 ∈ stage β α T θ) : BoundedHulls γ δ := by
  intro p hp
  have h := hr ⟨p,hp⟩
  rw [stage_limit hα hT lim] at h
  obtain ⟨i,hi,h⟩ := h
  let Y := stage β α T i
  exact ⟨preimage j Y,preimage_elementary j (hull_elementary _ _ _),
    (mem_preimage j ⟨p,hp⟩).2 h,m.preimage_initial j (hull_initial _ _ _),
    ((m.cut_preimage_le j Y).trans (point_eq β α T i).ge).trans_lt (lt i hi)⟩

theorem MapsOrdinal.row_eq (m : MapsOrdinal j δ α) (hα : α ≤ β) (T : Set ZFSet.{u}) (hT : T ⊆ (level γ).toSet)
    {θ : Ordinal.{u}} (lim : point β α (image j T) θ = δ) (lt : ∀ i < θ, point β α (image j T) i < δ) :
    row γ δ T = row β α (image j T) ∩ Iio δ := by
  have hY : image j T ⊆ (level β).toSet := fun _ ⟨x,_,e⟩ => e ▸ (j x).2
  have src := (m.image_stage j T hT θ lt).2.trans lim
  ext z
  refine ⟨fun ⟨hz,i,e⟩ => ?_,fun ⟨⟨_,i,e⟩,hz⟩ => ?_⟩
  · have hi : i < θ := lt_of_not_ge (fun le => (not_le_of_gt hz) (src.ge.trans ((point_mono m.below.le hT le).trans e.le)))
    have he := (m.image_stage j T hT i (fun k hk => lt k (hk.trans hi))).2
    exact ⟨⟨hz.trans_le (m.le j),i,he.symm.trans e⟩,hz⟩
  · have hi : i < θ := lt_of_not_ge (fun le => (not_le_of_gt hz) (lim.ge.trans ((point_mono hα hY le).trans e.le)))
    exact ⟨hz,i,(m.image_stage j T hT i (fun k hk => lt k (hk.trans hi))).2.trans e⟩

end
end Square.Jensen.Hull
