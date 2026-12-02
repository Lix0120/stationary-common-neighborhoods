import StationaryPH.Descent.Closed

namespace Descent

open Set Cardinal Extraction
universe u v w
variable {κ : Cardinal.{u}} {P : Type v} [Preorder P] {Q : Type w} [Preorder Q]

/-- Every intersection of fewer than κ dense open sets is dense. -/
def Distributive (κ : Cardinal.{u}) (P : Type v) [Preorder P] : Prop :=
  ∀ (J : Type u), #J < κ → ∀ D : J → Set P, (∀ j, IsLowerSet (D j)) →
    (∀ j p, ∃ q ≤ p, q ∈ D j) → ∀ p, ∃ q ≤ p, ∀ j, q ∈ D j

theorem distributive_of_closed (hc : ClosedBelow κ (univ : Set Q)) : Distributive κ Q := by
  classical
  intro J hJ D hopen hdense p₀
  letI : LinearOrder J := WellOrderingRel.isWellOrder.linearOrder
  letI : WellFoundedLT J := ⟨WellOrderingRel.isWellOrder.wf⟩
  let B := Iic p₀
  letI : Nonempty B := ⟨⟨p₀,le_rfl⟩⟩
  have hB := closedBelow_cone p₀ hc
  let lb (i : J) (f : Iio i → B) := if h : ∃ q : B, ∀ j, q ≤ f j then h.choose else Classical.arbitrary B
  have step (i : J) (f : Iio i → B) : ∃ q : B, q ≤ lb i f ∧ q.val ∈ D i := by
    obtain ⟨q,hq,hD⟩ := hdense i (lb i f).val
    exact ⟨⟨q,hq.trans (lb i f).prop⟩,hq,hD⟩
  let f : J → B := wellFounded_lt.fix fun i prev => (step i (fun j => prev j.val j.prop)).choose
  have he (i : J) : f i ≤ lb i (fun j => f j.val) ∧ (f i).val ∈ D i := by
    rw [show f i = _ from WellFounded.fix_eq _ _ _]
    exact (step i _).choose_spec
  have decreasing (i : J) : ∀ j < i, f i ≤ f j := by
    induction i using (wellFounded_lt (α := J)).induction with
    | h i ih =>
      have ha : Antitone (fun j : Iio i => f j.val) := by
        intro j k hjk
        rcases lt_or_eq_of_le hjk with h | rfl
        · exact ih k.val k.prop j.val h
        · rfl
      have h := lower_of_lt_closed hB ((mk_set_le (Iio i)).trans_lt hJ) _ ha
      intro j hj
      apply (he i).1.trans
      dsimp only [lb]
      split
      · rename_i hex
        exact hex.choose_spec ⟨j,hj⟩
      · contradiction
  have hf : Antitone f := fun j i h => by
    rcases lt_or_eq_of_le h with h | rfl
    · exact decreasing i j h
    · rfl
  obtain ⟨q,hq⟩ := lower_of_lt_closed hB hJ f hf
  exact ⟨q.val,q.prop,fun j => hopen j (hq j) (he j).2⟩

/-- Distributivity descends along a forcing projection. -/
theorem distributive_of_projection (π : Q → P) (hm : Monotone π) (hs : Function.Surjective π)
    (hl : ∀ q p, p ≤ π q → ∃ q' ≤ q, π q' ≤ p) (hQ : Distributive κ Q) : Distributive κ P := by
  intro J hJ D hopen hdense p₀
  obtain ⟨q₀,rfl⟩ := hs p₀
  have dense (j : J) (q : Q) : ∃ q' ≤ q, π q' ∈ D j := by
    obtain ⟨p,hp,hD⟩ := hdense j (π q)
    obtain ⟨r,hr,hrp⟩ := hl q p hp
    exact ⟨r,hr,hopen j hrp hD⟩
  obtain ⟨q,hq,hD⟩ := hQ J hJ (fun j => π ⁻¹' D j) (fun j _ _ h he => hopen j (hm h) he) dense q₀
  exact ⟨π q,hm hq,hD⟩

end Descent
