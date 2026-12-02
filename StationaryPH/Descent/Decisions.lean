import StationaryPH.Descent.Internal
import StationaryPH.Descent.Pattern

namespace Descent

open Set Cardinal Extraction
universe u

/-- Lemma 2.5 in condition form, with (2.1) as the hypothesis on decisions. -/
theorem stationaryPattern_of_decisions {κ Λ : Cardinal.{u}} {P : Type u} [Preorder P] [Nonempty P]
    (hκ : κ.IsRegular) (hΛ : ℵ₀ ≤ Λ) (hsmall : Λ < κ)
    (hp : ∀ θ, ℵ₀ ≤ θ → θ < κ → θ ^< Λ < κ)
    (hclosed : ClosedBelow (Order.succ Λ) (univ : Set P))
    (c : PairColoring κ.ord.toType Λ.ord.toType) (f : P → κ.ord.toType → Λ.ord.toType → Prop)
    (hm : ∀ {p q}, q ≤ p → ∀ {x i}, f p x i → f q x i)
    (htotal : ∀ p x, ∃ q ≤ p, ∃ i, f q x i)
    (hstat : ∀ p (s : Set (κ.ord.toType × Λ.ord.toType)), #s ≤ Λ →
      (∀ a ∈ s, f p a.1 a.2) → Stationary (constraints c s)) :
    ∃ (B : Set κ.ord.toType) (i : Λ.ord.toType), StationaryPattern c i B := by
  obtain ⟨p,A,hA,hcover,hedge⟩ := internal_stationary_cover hκ hΛ hsmall hclosed c f hm htotal hstat
  exact stationaryPattern_of_cover hκ hΛ hsmall hp p hclosed c (goodClass f c)
    (fun {_ _} h {_ _} hx => goodClass_mono hm h hx) hA (fun x hx q hq => hcover q hq x hx) hedge

end Descent
