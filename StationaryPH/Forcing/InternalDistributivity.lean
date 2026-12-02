import StationaryPH.Forcing.InternalDescent

namespace Forcing.SetFormula
open Set Cardinal FirstOrder Extraction.InternalSets InternalDescent
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {P : Type u} [Preorder P] {w : P → ZFSet.{u}} {ν : Cardinal.{u}}

/-- Every intersection of a sequence in V of δ < ν dense open sets is dense, if P is internally <ν-closed in V. -/
theorem PosetIn.internallyDistributive (m : PosetIn V w) (modV : ZFCMinus V) (hw : Function.Injective w)
    (cl : InternallyClosed V w ν) {δ : Ordinal.{u}} (hd : δ < ν.ord)
    (hdom : ZFSet.range (ordinalValue (K := δ.toType)) ∈ V) (R : V) (D : δ.toType → Set P)
    (hR : ∀ i p, ZFSet.pair (ordinalValue i) (w p) ∈ R.1 ↔ p ∈ D i)
    (openD : ∀ i, IsLowerSet (D i)) (dense : ∀ i p, ∃ q ≤ p, q ∈ D i) :
    ∀ t : P, ∃ q ≤ t, ∀ i, q ∈ D i := by
  intro t
  obtain ⟨step,⟨op⟩,chosen⟩ := chooseStep modV m hw R t
  let F (a g) := w (step a g)
  let tr := DefinableOperation.recursionGraph F
  let f (a : ZFSet.{u}) := step a (tr a)
  have trace (a : ZFSet.{u}) : tr a = graph (fun x : a.toSet => x.1) (fun x => w (f x.1)) :=
    DefinableOperation.recursionGraph_eq F a
  have memTrace (a j : ZFSet.{u}) (q : P) : ZFSet.pair j (w q) ∈ tr a ↔ j ∈ a ∧ f j = q := by
    rw [trace,pair_mem_graph]
    exact ⟨fun ⟨b,he,h⟩ => ⟨he ▸ b.2,he ▸ hw h⟩,fun ⟨hj,h⟩ => ⟨⟨j,hj⟩,rfl,congrArg w h⟩⟩
  let good (a) := Candidate (ZFSet.range w) (orderCode w) R.1 (w t) a (tr a) (w (f a))
  have lower (a : ZFSet.{u}) (ha : a ∈ V) (η : Ordinal.{u}) (hη : η < ν.ord)
      (dom : ZFSet.range (ordinalValue (K := η.toType)) = a) (prev : ∀ j ∈ a, good j) :
      ∃ s ≤ t, ∀ j ∈ a, s ≤ f j := by
    let v := ordinalValue (K := η.toType)
    let g (i : η.toType) := f (v i)
    have hv (i : η.toType) : v i ∈ a := dom ▸ ZFSet.mem_range.2 ⟨i,rfl⟩
    by_cases hz : 0 < η
    · have eqn : graph v (w ∘ g) = tr a := by
        rw [trace]
        apply ZFSet.ext; intro z; rw [graph,graph,ZFSet.mem_range,ZFSet.mem_range]
        constructor
        · rintro ⟨i,rfl⟩; exact ⟨⟨v i,hv i⟩,rfl⟩
        · rintro ⟨i,rfl⟩
          obtain ⟨j,e⟩ := ZFSet.mem_range.1 (show i.val ∈ ZFSet.range v from by rw [show ZFSet.range v = a from dom]; exact i.2)
          exact ⟨j,congrArg (fun x => ZFSet.pair x (w (f x))) e⟩
      have hg : graph ordinalValue (w ∘ g) ∈ V := eqn.symm ▸ op.recursionGraph_mem modV ha
      have ant : Antitone g := by
        intro i j hij
        rcases lt_or_eq_of_le hij with h|rfl
        · apply (pair_mem_orderCode hw _ _).1
          exact (prev (v j) (hv j)).2.2 (w (g i)) (ZFSet.mem_range.2 ⟨_,rfl⟩) (v i)
            ((memTrace _ _ _).2 ⟨ordinalValue_mem_of_lt h,rfl⟩)
        · rfl
      obtain ⟨s,hs⟩ := cl η hz hη g hg ant
      obtain ⟨i⟩ := Ordinal.toType_nonempty_iff_ne_zero.2 hz.ne'
      refine ⟨s,(hs i).trans ((pair_mem_orderCode hw _ _).1 (prev _ (hv i)).2.1),?_⟩
      intro j hj
      obtain ⟨i,he⟩ := ZFSet.mem_range.1 (dom.symm ▸ hj)
      exact he ▸ hs i
    · refine ⟨t,le_rfl,?_⟩
      intro j hj
      obtain ⟨i,_⟩ := ZFSet.mem_range.1 (dom.symm ▸ hj)
      exact (hz (bot_lt_iff_ne_bot.2 (Ordinal.toType_nonempty_iff_ne_zero.1 ⟨i⟩))).elim
  have hall (i : δ.toType) : good (ordinalValue i) := by
    induction i using (wellFounded_lt (α := δ.toType)).induction with
    | h i ih =>
      let η := Ordinal.typein (α := δ.toType) (· < ·) i
      have hi : η < δ := Ordinal.typein_lt_self i
      let e := Ordinal.principalSegToType hi
      have top : e.top = i := (Ordinal.typein (· < ·)).injective ((Ordinal.typein_top e).trans (Ordinal.type_toType η))
      have Hdom := (range_ordinalValue_principal e).trans (congrArg ordinalValue top)
      have prev (z) (hz : z ∈ ordinalValue i) : good z := by
        obtain ⟨j,hj,rfl⟩ := mem_ordinalValue_iff.1 hz; exact ih j hj
      have hm := modV.transitive hdom (ZFSet.mem_range.2 ⟨i,rfl⟩)
      obtain ⟨s,hs,hl⟩ := lower (ordinalValue i) hm η (hi.trans hd) Hdom prev
      obtain ⟨q,hq,hm⟩ := dense i s
      apply chosen _ _ ⟨q,(hR i q).2 hm,(pair_mem_orderCode hw _ _).2 (hq.trans hs),?_⟩
      intro z hz j hj
      obtain ⟨r,rfl⟩ := ZFSet.mem_range.1 hz
      obtain ⟨hj,he⟩ := (memTrace _ _ _).1 hj
      exact (pair_mem_orderCode hw _ _).2 (he ▸ hq.trans (hl j hj))
  obtain ⟨q,hq,hl⟩ := lower _ hdom δ hd rfl (by
    intro x hx; obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hx; exact hall i)
  exact ⟨q,hq,fun i => openD i (hl _ (ZFSet.mem_range.2 ⟨i,rfl⟩)) ((hR _ _).1 (hall i).1)⟩

end
end Forcing.SetFormula
