import StationaryPH.Forcing.ForcedClubs

namespace Forcing.ForcedEmbedding
open Set Cardinal FirstOrder Extraction Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {κ Λ : Cardinal.{u}} {W : Set ZFSet.{u}} {Q : Type u} [Preorder Q] [OrderTop Q]
    {p : Q} (j : ForcedEmbedding W κ Q p)
    (hΛ : Λ < κ) (c : PairColoring κ.ord.toType Λ.ord.toType) (hc : Coding.coloringGraphWith (vertex κ) (vertex Λ) c ∈ W)

abbrev row := internalColorRow j.source j.kappa_mem hΛ c hc
abbrev colorValue (x : κ.ord.toType) (i : Λ.ord.toType) := j.value (j.row hΛ c hc x i)
abbrev colorName := Descent.nameOfValues (j.colorValue hΛ c hc)

theorem total (hu : ℵ₀ ≤ κ) (hW : ClosedSequences W (Order.succ Λ)) :
    Descent.TotalOn (j.colorName hΛ c hc) p κ Λ := by
  intro q hq x
  let sx := ({x} : Set κ.ord.toType)
  have hcode : subsetCode (vertex κ) sx = {vertex κ x} := by
    apply ZFSet.ext; intro y; simp [sx,mem_subsetCode,eq_comm]
  let a : j.algebra := ⟨sx,show subsetCode (vertex κ) sx ∈ W from hcode.symm ▸
    (show ({vertex κ x} : ZFSet) ∈ W by simpa using j.source.pair_mem (j.ord x).2 (j.ord x).2)⟩
  letI := Cardinal.noMaxOrder hu
  obtain ⟨d,hd⟩ := exists_gt x
  have H := (j.compl (a := a) hq).2 (fun r hr => j.bounded a d (fun _ hy => (show _ = x from hy) ▸ hd) r (hr.trans hq))
  have le : aᶜ.val ⊆ ⋃ i, (j.row hΛ c hc x i).1 := by
    intro y hy
    have hxy : x ≠ y := fun e => hy e.symm
    exact mem_iUnion.2 ⟨c ⟨s(x,y),fun h => hxy (Sym2.mk_isDiag_iff.1 h)⟩,hxy,rfl⟩
  obtain ⟨r,hr,i,hi⟩ := j.cover (Order.succ_le_of_lt hΛ) hW
    (show #Λ.ord.toType < Order.succ Λ by rw [mk_ord_toType]; exact Order.lt_succ _) (j.row hΛ c hc x) aᶜ le hq H
  exact ⟨r,hr,i,(Descent.assigned_nameOfValues _ _ _ _).2 hi⟩

theorem unique {q : Q} (hq : q ≤ p) (x : κ.ord.toType) (i k : Λ.ord.toType)
    (hi : Descent.assigned (j.colorName hΛ c hc) q x i) (hk : Descent.assigned (j.colorName hΛ c hc) q x k) :
    i = k := by
  by_contra h
  let f := j.row hΛ c hc x
  have le : f i ≤ (f k)ᶜ := fun _ hy hy' => h (hy.2.symm.trans hy'.2)
  have he := (j.compl hq).1 (j.monotone le hq ((Descent.assigned_nameOfValues _ _ _ _).1 hi))
  exact he q le_rfl ((Descent.assigned_nameOfValues _ _ _ _).1 hk)

theorem restrictions (hW : ClosedSequences W (Order.succ Λ)) (hne : Nonempty κ.ord.toType)
    (q : Q) (hq : q ≤ p) (t : Set (κ.ord.toType × Λ.ord.toType)) (ht : #t ≤ Λ)
    (h : Name.ForcesSubset (check (subsetCode Descent.entry t)) (j.colorName hΛ c hc) q) :
    StationaryOver W (Descent.constraints c t) := by
  let f (i : t) := (j.row hΛ c hc i.val.1 i.val.2)ᶜ
  have hi (i : t) : q ∈ (j.value (j.row hΛ c hc i.val.1 i.val.2)).val :=
    (Descent.assigned_nameOfValues _ _ _ _).1 ((forcesSubset_check_left _ _ _).1 h _ (mem_subsetCode.2 ⟨i.val,i.2,rfl⟩))
  intro C hC hclub
  let a : j.algebra := ⟨C,hC⟩
  by_contra H
  have le : a.val ⊆ ⋃ i, (f i).1 := by
    intro y hy
    by_contra hs
    apply H
    refine ⟨y,fun b hb => ?_,hy⟩
    by_contra hn
    exact hs (mem_iUnion.2 ⟨⟨b,hb⟩,hn⟩)
  obtain ⟨r,hr,i,hf⟩ := j.cover (Order.succ_le_of_lt hΛ) hW (Order.lt_succ_iff.2 ht) f a le hq
    ((j.value a).val.lower hq (j.club a hclub hne))
  exact (j.compl (hr.trans hq)).1 hf r le_rfl ((j.value _).val.lower hr (hi i))

end
end Forcing.ForcedEmbedding
