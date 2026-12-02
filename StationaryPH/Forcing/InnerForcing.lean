import StationaryPH.Forcing.InnerModel
import StationaryPH.Iteration.InternalGeneric

namespace Forcing.ForcedEmbedding
open Set Cardinal FirstOrder SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {P Q : Type u} [Preorder P] [Preorder Q] [OrderTop Q] {W : Set ZFSet.{u}} {κ : Cardinal.{u}}
variable {w : P → ZFSet.{u}} (j : ForcedEmbedding W κ Q ⊤) (m : PosetIn W w)

abbrev innerCarrier : j.T := j.image ⟨_,m.carrier⟩
abbrev innerOrder : j.T := j.image ⟨_,m.order⟩

def innerForces {α : Type} {n : ℕ} (φ : setLanguage.BoundedFormula α n) (a : α → j.T) (b : Fin n → j.T)
    (x : j.T) (s : Q) : Prop :=
  Holds j.T (forcingFormula φ (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) (Sum.inr (1 : Fin 3)) (.inr 2) (.inr 0))
    (Sum.elim (Sum.elim a b) ![x,j.innerCarrier m,j.innerOrder m]) s

def locallyInner (H : Name Q) {α : Type} {n : ℕ} (φ : setLanguage.BoundedFormula α n) (a : α → j.T)
    (b : Fin n → j.T) (q : Q) : Prop := ∀ t ≤ q, ∃ s ≤ t, ∃ x : j.T, x.1.ForcesMem H s ∧ j.innerForces m φ a b x s

abbrev innerEq := innerForces j m (isEq (0 : Fin 2) 1)
abbrev innerMem := innerForces j m (isMem (0 : Fin 2) 1)

structure AtomicInnerTruth (H : Name Q) : Prop where
  eq (a b : j.T) (q : Q) (ha : j.InnerName (j.innerCarrier m) a q) (hb : j.InnerName (j.innerCarrier m) b q) :
    (Name.valuation H a.1).ForcesEq (Name.valuation H b.1) q ↔ j.locallyInner m H (isEq (0 : Fin 2) 1) ![a,b] Fin.elim0 q
  mem (a b : j.T) (q : Q) (ha : j.InnerName (j.innerCarrier m) a q) (hb : j.InnerName (j.innerCarrier m) b q) :
    (Name.valuation H a.1).ForcesMem (Name.valuation H b.1) q ↔ j.locallyInner m H (isMem (0 : Fin 2) 1) ![a,b] Fin.elim0 q

end
end Forcing.ForcedEmbedding
