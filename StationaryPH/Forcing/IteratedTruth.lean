import StationaryPH.Forcing.InnerExtensionality
import StationaryPH.Forcing.InnerTags

namespace Forcing.ForcedEmbedding
open Set FirstOrder Cardinal SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {P Q : Type u} [Preorder P] [Preorder Q] [OrderTop Q] {W : Set ZFSet.{u}} {κ : Cardinal.{u}} {H : Name Q}
variable {w : P → ZFSet.{u}} {α : Type} [Finite α] {n : ℕ}
variable {j : ForcedEmbedding W κ Q ⊤} {m : PosetIn W w}

theorem GenericName.atomic_inner_truth (g : j.GenericName (j.innerCarrier m) H) (hw : Function.Injective w)
    (ord : ∀ p q, w q ⊆ w p ↔ p ≤ q) : j.AtomicInnerTruth m H :=
  (show j.AtomicLaws m H from ⟨g.local_extensionality hw ord,fun _ _ _ => g.local_membership hw ord⟩).truth

/-- The iterated forcing theorem for every formula and every tuple of locally valid names. -/
theorem GenericName.forcing_theorem (g : j.GenericName (j.innerCarrier m) H) (hw : Function.Injective w)
    (ord : ∀ p q, w q ⊆ w p ↔ p ≤ q) (φ : setLanguage.BoundedFormula α n) (a : α → j.T) (b : Fin n → j.T) (q : Q)
    (valid : ∀ i, j.InnerName (j.innerCarrier m) (Sum.elim a b i) q) :
    ForcesIn (j.innerModel (j.innerCarrier m) H) φ (fun i => Name.valuation H (a i).1) (fun i => Name.valuation H (b i).1) q ↔
      j.locallyInner m H φ a b q := g.inner_truth hw ord (g.atomic_inner_truth hw ord) φ a b q valid

end
end Forcing.ForcedEmbedding
