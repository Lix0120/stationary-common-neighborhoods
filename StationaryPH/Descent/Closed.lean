import StationaryPH.QuotientIdeal

/-! Lower bounds of decreasing well-ordered families of conditions. -/

namespace Descent

open Set Cardinal Ordinal Extraction
open scoped Cardinal Ordinal
universe u v
variable {κ Λ : Cardinal.{u}} {P : Type v} [Preorder P] [Nonempty P]

/-- A decreasing family indexed by a well-order of cardinality less than κ has a lower bound. -/
theorem lower_of_lt_closed (hc : ClosedBelow κ (univ : Set P))
    {J : Type u} [LinearOrder J] [WellFoundedLT J] (hJ : #J < κ) (f : J → P) (hf : Antitone f) :
    ∃ p, ∀ j, p ≤ f j := by
  classical
  cases isEmpty_or_nonempty J with
  | inl h => exact ⟨Classical.arbitrary P, fun j => isEmptyElim j⟩
  | inr h =>
    let δ := typeLT J
    let e : δ.toType ≃o J := OrderIso.ofRelIsoLT (Classical.choice (Ordinal.type_eq.mp (Ordinal.type_toType δ)))
    have h₀ : 0 < δ := lt_of_le_of_ne (bot_le : (0 : Ordinal) ≤ δ) (Ne.symm (Ordinal.type_ne_zero_iff_nonempty.mpr h))
    have hδ : δ < κ.ord := Cardinal.lt_ord.mpr (by simpa [δ, Ordinal.card_type] using hJ)
    obtain ⟨p,_,hp⟩ := hc δ h₀ hδ (fun j => f (e j)) (hf.comp_monotone e.monotone) (by simp)
    exact ⟨p, fun j => by simpa using hp (e.symm j)⟩

/-- A well-ordered decreasing family of at most Λ conditions has a lower bound. -/
theorem lower_of_closed (hc : ClosedBelow (Order.succ Λ) (univ : Set P))
    {J : Type u} [LinearOrder J] [WellFoundedLT J] (hJ : #J ≤ Λ) (f : J → P) (hf : Antitone f) :
    ∃ p, ∀ j, p ≤ f j := lower_of_lt_closed hc (Order.lt_succ_iff.mpr hJ) f hf

omit [Nonempty P] in
/-- The cone below a condition preserves closure under descending families. -/
theorem closedBelow_cone (p₀ : P) (hc : ClosedBelow κ (univ : Set P)) :
    ClosedBelow κ (univ : Set (Iic p₀)) := by
  intro δ hδ hΛ f hf _
  obtain ⟨p,_,hp⟩ := hc δ hδ hΛ (fun j => (f j).val) (fun _ _ h => hf h) (by simp)
  haveI : Nonempty δ.toType := Ordinal.toType_nonempty_iff_ne_zero.mpr hδ.ne'
  let j := Classical.arbitrary δ.toType
  exact ⟨⟨p,(hp j).trans (f j).prop⟩, trivial, hp⟩

end Descent
