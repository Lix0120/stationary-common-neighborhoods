import StationaryPH.Stationary
import StationaryPH.Descent.Closed

/-! The descending tree of conditions in Lemma 2.4. -/

namespace Descent

open Set Cardinal Ordinal Extraction
open scoped Cardinal Ordinal
universe u
variable {κ Λ : Cardinal.{u}} {P : Type u} [Preorder P] [Nonempty P]

private noncomputable def lower {J : Type u} (f : J → P) : P := by
  classical
  exact if h : ∃ p, ∀ j, p ≤ f j then h.choose else Classical.arbitrary P

private theorem lower_le {J : Type u} (f : J → P) (h : ∃ p, ∀ j, p ≤ f j) (j : J) : lower f ≤ f j := by
  rw [lower, dif_pos h]
  exact h.choose_spec j

omit [Preorder P] [Nonempty P] in
private theorem branches_small {J : Type u} (hκ : κ.IsRegular) (hu : ℵ₀ < κ) (hΛ : Λ < κ)
    (hp : ∀ θ, ℵ₀ ≤ θ → θ < κ → θ ^< Λ < κ) (hJ : #J < Λ)
    (S : J → Set P) (hS : ∀ j, #(S j) < κ) : #(∀ j, S j) < κ := by
  let θ := max ℵ₀ (⨆ j, #(S j))
  have hθ : θ < κ := max_lt hu (iSup_lt_of_isRegular hκ (hJ.trans hΛ) hS)
  refine lt_of_le_of_lt ?_ (hp θ (le_max_left _ _) hθ)
  apply le_trans _ (Cardinal.le_powerlt θ hJ)
  rw [mk_pi, ← prod_const' J θ]
  apply Cardinal.prod_le_prod
  intro j
  exact (le_ciSup (Cardinal.bddAbove_of_small _) j).trans (le_max_right _ _)

private noncomputable def level {J : Type u} [LinearOrder J] [WellFoundedLT J]
    (D : J → P → Set P) (i : J) : Set P :=
  wellFounded_lt.fix (fun i prev => ⋃ b : (j : Iio i) → prev j.val j.prop,
    D i (lower (fun j => (b j).val))) i

private theorem level_eq {J : Type u} [LinearOrder J] [WellFoundedLT J] (D : J → P → Set P) (i : J) :
    level D i = ⋃ b : (j : Iio i) → level D j.val, D i (lower (fun j => (b j).val)) :=
  WellFounded.fix_eq _ _ _

/-- Equation (2.3). The intersection is stationary for every set of fewer than κ conditions below p. -/
theorem descend_cover (hκ : κ.IsRegular) (hinf : ℵ₀ ≤ Λ) (hΛ : Λ < κ)
    (hp : ∀ θ, ℵ₀ ≤ θ → θ < κ → θ ^< Λ < κ)
    (hc : ClosedBelow (Order.succ Λ) (univ : Set P))
    (U : Λ.ord.toType → P → Set κ.ord.toType) (hm : ∀ i, Monotone (U i))
    {A : Set κ.ord.toType} (hA : Stationary A) (hcover : ∀ p, ∀ x ∈ A, ∃ i, x ∈ U i p) :
    ∃ (p : P) (i : Λ.ord.toType), ∀ D : Set P, D ⊆ Iic p → #D < κ →
      Stationary {x | ∀ q ∈ D, x ∈ U i q} := by
  classical
  let J := Λ.ord.toType
  by_contra! h
  choose D hDp hDsize hnull using h
  let S (i : J) := level (fun j p => D p j) i
  let Node (i : J) := (j : Iio i) → S j.val
  have small (i : J) : #(S i) < κ := by
    induction i using (wellFounded_lt (α := J)).induction with
    | h i ih =>
      have hnode := branches_small hκ (hinf.trans_lt hΛ) hΛ hp (mk_Iio_ord_toType i)
        (fun j : Iio i => S j.val) (fun j => ih j.val j.prop)
      rw [show S i = _ from level_eq _ i]
      exact mk_iUnion_le_sum_mk.trans_lt (sum_lt_of_isRegular hκ hnode (fun _ => hDsize _ i))
  have nodeSmall (i : J) : #(Node i) < κ :=
    branches_small hκ (hinf.trans_lt hΛ) hΛ hp (mk_Iio_ord_toType i) _ (fun j => small j.val)
  let E (i : J) (b : Node i) := {x | ∀ q ∈ D (lower (fun j => (b j).val)) i, x ∈ U i q}
  let I := nonstationaryIdeal hκ (hinf.trans_lt hΛ)
  have hNS := nonstationary_complete hκ (hinf.trans_lt hΛ)
  have hbad : I.Null (⋃ i, ⋃ b, E i b) := hNS J (by simpa [J] using hΛ) _ fun i =>
    hNS (Node i) (nodeSmall i) _ fun b => hnull _ i
  obtain ⟨x,hx,hout⟩ := Set.not_subset.mp (fun hs => (I.subset hs hbad) hA)
  have next (i : J) (b : Node i) : ∃ q : S i, q.val ∈ D (lower (fun j => (b j).val)) i ∧ x ∉ U i q.val := by
    have he : x ∉ E i b := fun hx => hout (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨b,hx⟩⟩)
    change ¬∀ q ∈ _, x ∈ U i q at he
    push_neg at he
    obtain ⟨q,hq,hxq⟩ := he
    have hqS : q ∈ S i := by
      rw [show S i = _ from level_eq _ i]
      exact mem_iUnion.mpr ⟨b,hq⟩
    exact ⟨⟨q,hqS⟩,hq,hxq⟩
  let f : (i : J) → S i := wellFounded_lt.fix (fun i prev => (next i (fun j => prev j.val j.prop)).choose)
  have step (i : J) : (f i).val ∈ D (lower (fun j : Iio i => (f j.val).val)) i ∧ x ∉ U i (f i).val := by
    rw [show f i = (next i (fun j => f j.val)).choose from WellFounded.fix_eq _ _ _]
    exact (next i _).choose_spec
  have decreasing (i : J) : ∀ j < i, (f i).val ≤ (f j).val := by
    induction i using (wellFounded_lt (α := J)).induction with
    | h i ih =>
      have ha : Antitone (fun j : Iio i => (f j.val).val) := by
        intro j k hjk
        rcases lt_or_eq_of_le hjk with h | rfl
        · exact ih k.val k.prop j.val h
        · rfl
      intro j hj
      exact (hDp _ i (step i).1).trans (lower_le _ (lower_of_closed hc (mk_Iio_ord_toType i).le _ ha) ⟨j,hj⟩)
  have hf : Antitone (fun i => (f i).val) := fun j i h => by
    rcases lt_or_eq_of_le h with h | rfl
    · exact decreasing i j h
    · rfl
  obtain ⟨q,hq⟩ := lower_of_closed hc (show #J ≤ Λ by simp [J]) _ hf
  obtain ⟨i,hi⟩ := hcover q x hx
  exact (step i).2 (hm i (hq i) hi)

omit [Nonempty P] in
/-- Lemma 2.4 below `p₀`, for all small intersections and the empty intersection. -/
theorem descend_cover_below (hκ : κ.IsRegular) (hinf : ℵ₀ ≤ Λ) (hΛ : Λ < κ)
    (hp : ∀ θ, ℵ₀ ≤ θ → θ < κ → θ ^< Λ < κ) (p₀ : P)
    (hc : ClosedBelow (Order.succ Λ) (univ : Set P))
    (U : Λ.ord.toType → P → Set κ.ord.toType) (hm : ∀ i, Monotone (U i))
    {A : Set κ.ord.toType} (hA : Stationary A) (hcover : ∀ p ≤ p₀, ∀ x ∈ A, ∃ i, x ∈ U i p) :
    ∃ p ≤ p₀, ∃ i : Λ.ord.toType, ∀ D : Set P, D ⊆ Iic p → #D < κ →
      Stationary {x | ∀ q ∈ D, x ∈ U i q} := by
  letI : Nonempty (Iic p₀) := ⟨⟨p₀,le_rfl⟩⟩
  obtain ⟨p,i,hi⟩ := descend_cover hκ hinf hΛ hp (closedBelow_cone p₀ hc)
    (fun i (p : Iic p₀) => U i p.val) (fun i _ _ h => hm i h) hA (fun p => hcover p.val p.prop)
  refine ⟨p.val,p.prop,i,?_⟩
  intro D hDp hD
  let D' := (Subtype.val : Iic p₀ → P) ⁻¹' D
  have hD' : #D' < κ := by
    let f (d : D') : D := ⟨d.val.val,d.prop⟩
    apply lt_of_le_of_lt (mk_le_of_injective (f := f) ?_) hD
    intro x y he
    exact Subtype.ext (Subtype.ext (congrArg (fun q : D => q.val) he))
  intro C hC
  obtain ⟨x,hx,hxC⟩ := hi D' (fun q hq => hDp hq) hD' C hC
  refine ⟨x,?_,hxC⟩
  intro q hq
  exact hx ⟨q,(hDp hq).trans p.prop⟩ hq

end Descent
