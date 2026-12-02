import StationaryPH.Square.SkolemImage

namespace Square.Jensen
open Set Function
universe u
noncomputable section

namespace Hull

theorem rank_collapse_le (S : Set ZFSet.{u}) (x : ZFSet.{u}) : (collapse S x).rank ≤ x.rank := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
    apply ZFSet.rank_le_iff.2
    intro z hz
    obtain ⟨y,hy,_,rfl⟩ := (mem_collapse S).1 hz
    exact (ih y hy).trans_lt (ZFSet.rank_lt_of_mem hy)

theorem collapse_fixed {S T : Set ZFSet.{u}} (tr : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ T → y ∈ x → y ∈ T)
    (sub : T ⊆ S) {x : ZFSet.{u}} (hx : x ∈ T) : collapse S x = x := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
    apply ZFSet.ext; intro z
    rw [mem_collapse]
    exact ⟨fun ⟨y,hy,_,eq⟩ => ((ih y hy (tr hx hy)).symm.trans eq) ▸ hy,
      fun h => ⟨z,h,sub (tr hx h),ih z h (tr hx h)⟩⟩

end Hull

namespace Skolem
theorem amenable_empty (α : Ordinal.{u}) : Amenable (level α).toSet ∅ := by
  intro x hx
  have e : x.sep (· ∈ (∅ : Set ZFSet.{u})) = ∅ := by
    apply ZFSet.ext; intro t; simp only [ZFSet.mem_sep,Set.mem_empty_iff_false,and_false,ZFSet.not_mem_empty]
  exact e ▸ (Expression.natCode_mem_closed (level_closed _) ⟨x,hx⟩ 0)

private theorem value_mono {β α : Ordinal.{u}} (le : β ≤ α) {A : Set ZFSet.{u}} {n : ℕ}
    {x y : (level β).toSet} (h : value A β n x = some y) :
    value A α n ⟨x.1,level_mono le x.2⟩ = some ⟨y.1,level_mono le y.2⟩ := by
  obtain ⟨d,hd⟩ := value_eq_some.1 h
  exact value_eq_some.2 ⟨⟨d.1,level_mono le d.2⟩,hd⟩

/-- The Σ₁ Skolem hull in Jα of a transitive set closed under ordered pairs
is itself a J-level. Jensen uses the case S = Jγ in Lemma 2.13. -/
theorem image_eq_level {S : Set ZFSet.{u}} {α : Ordinal.{u}} (sub : S ⊆ (level α).toSet) (ne : S.Nonempty)
    (tr : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ S → y ∈ x → y ∈ S)
    (pairs : ∀ x ∈ S, ∀ y ∈ S, ZFSet.pair x y ∈ S) :
    ∃ β ≤ α, image ∅ α S = (level β).toSet := by
  let X := image (∅ : Set ZFSet.{u}) α S
  have sX : S ⊆ X := subset_image (amenable_empty _) sub
  have Xα : X ⊆ (level α).toSet := image_subset _ _ _
  have hc : WitnessClosed ∅ X α := image_witnessClosed (amenable_empty _) sub ne pairs
  obtain ⟨β,j,rj,inv,law⟩ := WitnessClosed.condensation Xα hc
  have B : collapsedPredicate X ∅ = ∅ := by
    apply Set.ext; intro z; exact ⟨fun ⟨_,h,_⟩ => h,False.elim⟩
  have lift {ι : Type} [Fintype ι] (P : SigmaDef.Pred.{u} ι) (hP : SigmaDef P) (v : ι → (level β).toSet)
      (nβ : (level β).toSet.Nonempty) : P α ∅ (j ∘ v) ↔ P β ∅ v := by
    apply ((hP.choose_spec α ∅ (ne.mono sub) _).symm.trans _)
    have e := law hP.choose v
    rw [B] at e
    exact e.trans (hP.choose_spec β ∅ nβ _)
  have inj : Injective j := by
    intro v w e
    exact (lift _ (SigmaDef.eq (0 : Fin 2) 1) ![v,w] ⟨v.1,v.2⟩).1 e
  have eq (t : (level β).toSet) : Hull.collapse X (j t).1 = t.1 := by
    have h : (j t).1 ∈ X := rj ▸ (Set.mem_range_self t)
    obtain ⟨a,ha,ea⟩ := inv ⟨(j t).1,h⟩
    exact ha.symm.trans (congrArg Subtype.val (inj (Subtype.ext ea)))
  have le : β ≤ α := by
    by_contra! h
    let t : (level β).toSet := ⟨level α,level_mem_level h⟩
    have hle := Hull.rank_collapse_le X (j t).1
    rw [eq t] at hle
    exact not_le_of_gt (ZFSet.rank_lt_of_mem (j t).2) hle
  have fix (t : (level β).toSet) : (j t).1 = t.1 := by
    obtain ⟨i,x,y,hx,hi,ey⟩ : (j t).1 ∈ X := rj ▸ Set.mem_range_self t
    obtain ⟨b,hb,eb⟩ := inv ⟨x.1,sX hx⟩
    have bx := hb.trans (Hull.collapse_fixed tr sX hx)
    have gx : j b = x := Subtype.ext eb
    have gy : j t = y := Subtype.ext ey.symm
    have hβ : value ∅ β i b = some t := (lift _ (SigmaDef.graph i (0 : Fin 2) 1) ![b,t] ⟨t.1,t.2⟩).1 (by
      change value ∅ α i (j b) = some (j t)
      rwa [gx,gy])
    have hα := value_mono le hβ
    rw [show (⟨b.1,level_mono le b.2⟩ : (level α).toSet) = x from Subtype.ext bx] at hα
    exact ey.symm.trans (congrArg Subtype.val (Option.some.inj (hi.symm.trans hα)))
  refine ⟨β,le,?_⟩
  change X = (level β).toSet
  rw [← rj]
  exact Set.ext fun x => ⟨fun ⟨t,ht⟩ => (ht.symm.trans (fix t)).symm ▸ t.2,fun hx => ⟨⟨x,hx⟩,fix ⟨x,hx⟩⟩⟩

end Skolem
end
end Square.Jensen
