import StationaryPH.Forcing.InnerTransfer
import StationaryPH.Forcing.InnerForcing

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {δ α : Type} {n : ℕ}

private abbrev fFormula (φ : setLanguage.BoundedFormula δ n) : Fml ((δ ⊕ Fin n) ⊕ Fin 3) :=
  forcingFormula φ (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) (.inr 1) (.inr 2) (.inr 0)

def atVars (v : δ → α) (xs : Fin n → α) (d o p : α) : (δ ⊕ Fin n) ⊕ Fin 3 → α :=
  Sum.elim (Sum.elim v xs) ![p,d,o]

def forcingAt (φ : setLanguage.BoundedFormula δ n) (v : δ → α) (xs : Fin n → α) (d o p : α) : Fml α :=
  (fFormula φ).relabel (atVars v xs d o p)

theorem realize_forcingAt {P : Type u} [Preorder P] {w : P → ZFSet.{u}} {W : Set ZFSet.{u}}
    (m : PosetIn W w) (hw : Function.Injective w) (W₀ : ZFCMinus W)
    (φ : setLanguage.BoundedFormula δ n) (v : δ → α) (xs : Fin n → α) (d o t : α) (ρ : α → W)
    (hd : (ρ d).1 = ZFSet.range w) (ho : (ρ o).1 = orderCode w)
    (a : δ → internalNames W w) (b : Fin n → internalNames W w) (p : P)
    (ha : ∀ i, (ρ (v i)).1 = (a i).1.code w) (hb : ∀ i, (ρ (xs i)).1 = (b i).1.code w) (hp : (ρ t).1 = w p) :
    (forcingAt φ v xs d o t).Realize ρ ↔ Forces (internalNames W w) φ a b p := by
  rw [forcingAt,Language.Formula.realize_relabel]
  exact realize_forcingFormula hw W₀ m φ (ρ ∘ atVars v xs d o t) (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) (.inr 1) (.inr 2) (.inr 0) hd ho a b p ha hb hp

theorem holds_forcingAt {P Q : Type u} [Preorder P] [Preorder Q] [OrderTop Q] {W : Set ZFSet.{u}} {κ : Cardinal.{u}} {w : P → ZFSet.{u}}
    (j : ForcedEmbedding W κ Q ⊤) (m : PosetIn W w)
    (φ : setLanguage.BoundedFormula δ n) (v : δ → α) (xs : Fin n → α) (d o t : α) (ρ : α → j.T)
    (hd : ρ d = j.innerCarrier m) (ho : ρ o = j.innerOrder m) (q : Q) :
    Holds j.T (forcingAt φ v xs d o t) ρ q ↔ j.innerForces m φ (ρ ∘ v) (ρ ∘ xs) (ρ t) q := by
  rw [forcingAt,holds_relabel]
  have eq : ρ ∘ atVars v xs d o t = Sum.elim (Sum.elim (ρ ∘ v) (ρ ∘ xs)) ![ρ t,j.innerCarrier m,j.innerOrder m] := by
    funext i
    rcases i with x|x
    · cases x <;> rfl
    · fin_cases x
      exacts [rfl,hd,ho]
  rw [eq]
  rfl

end
end Forcing.SetFormula
