import StationaryPH.Forcing.Truth
import StationaryPH.Forcing.Mixing
import Mathlib.ModelTheory.Semantics

namespace Forcing
open Set FirstOrder
universe u v

/-- The first-order language with the single binary relation ∈. -/
inductive MembershipSymbol : ℕ → Type
  | mem : MembershipSymbol 2

def setLanguage : Language := ⟨fun _ => Empty, MembershipSymbol⟩
  deriving Language.IsRelational

instance membershipStructure (W : Set ZFSet.{u}) : setLanguage.Structure W where
  RelMap | .mem => fun x => (x 0).val ∈ (x 1).val

namespace SetFormula

variable {P : Type u} [Preorder P] {α : Type v}

/-- Every term of the language of set theory is a variable. -/
def varOf {β : Type*} : setLanguage.Term β → β
  | .var x => x
  | .func f _ => nomatch f

theorem realize_term {β : Type*} {W : Set ZFSet.{u}} (t : setLanguage.Term β) (v : β → W) :
    t.realize v = v (varOf t) := by
  cases t with
  | var => rfl
  | func f _ => exact nomatch f

abbrev nameOf {T : Set (Name P)} {n : ℕ} (v : α → T) (xs : Fin n → T)
    (t : setLanguage.Term (α ⊕ Fin n)) : Name P := (Sum.elim v xs (varOf t)).val

/-- The forcing relation over a family T of ground-model names. -/
def Forces (T : Set (Name P)) : ∀ {n}, setLanguage.BoundedFormula α n →
    (α → T) → (Fin n → T) → P → Prop
  | _, .falsum, _, _, _ => False
  | _, .equal s t, v, xs, p => (nameOf v xs s).ForcesEq (nameOf v xs t) p
  | _, .rel .mem t, v, xs, p => (nameOf v xs (t 0)).ForcesMem (nameOf v xs (t 1)) p
  | _, .imp φ ψ, v, xs, p => ∀ q ≤ p, Forces T φ v xs q → Forces T ψ v xs q
  | _, .all φ, v, xs, p => ∀ a : T, Forces T φ v (Fin.snoc xs a) p

theorem forces_mono (T : Set (Name P)) {n} (φ : setLanguage.BoundedFormula α n)
    (v : α → T) (xs : Fin n → T) {p q : P} (hq : q ≤ p) :
    Forces T φ v xs p → Forces T φ v xs q := by
  induction φ generalizing p q with
  | falsum => exact id
  | equal => exact Name.forcesEq_mono hq
  | rel R _ => cases R; exact Name.forcesMem_mono hq
  | imp _ _ _ _ => exact fun h r hr => h r (hr.trans hq)
  | all φ ih => exact fun h a => ih _ hq (h a)

theorem forces_of_dense (T : Set (Name P)) {n} (φ : setLanguage.BoundedFormula α n)
    (v : α → T) (xs : Fin n → T) (p : P)
    (h : ∀ q ≤ p, ∃ r ≤ q, Forces T φ v xs r) : Forces T φ v xs p := by
  induction φ generalizing p with
  | falsum => obtain ⟨_,_,hf⟩ := h p le_rfl; exact hf
  | equal => exact Name.forcesEq_of_dense h
  | rel R _ => cases R; exact Name.forcesMem_of_dense h
  | imp φ ψ _ ih =>
    intro q hq hφ
    apply ih xs q
    intro r hr
    obtain ⟨s,hs,himp⟩ := h r (hr.trans hq)
    exact ⟨s,hs,himp s le_rfl (forces_mono T φ v xs (hs.trans hr) hφ)⟩
  | all φ ih =>
    intro a
    apply ih (Fin.snoc xs a) p
    intro q hq
    obtain ⟨r,hr,hall⟩ := h q hq
    exact ⟨r,hr,hall a⟩

def impDeciders {T : Set (Name P)} {n} (φ ψ : setLanguage.BoundedFormula α n)
    (v : α → T) (xs : Fin n → T) : Set P :=
  {p | Forces T (.imp φ ψ) v xs p ∨ (Forces T φ v xs p ∧ ∀ q ≤ p, ¬ Forces T ψ v xs q)}

def allDeciders {T : Set (Name P)} {n} (φ : setLanguage.BoundedFormula α (n+1))
    (v : α → T) (xs : Fin n → T) : Set P :=
  {p | Forces T (.all φ) v xs p ∨ ∃ a : T, ∀ q ≤ p, ¬ Forces T φ v (Fin.snoc xs a) q}

theorem impDeciders_dense {T : Set (Name P)} {n} (φ ψ : setLanguage.BoundedFormula α n)
    (v : α → T) (xs : Fin n → T) (p : P) : ∃ q ≤ p, q ∈ impDeciders φ ψ v xs := by
  classical
  by_cases h : Forces T (.imp φ ψ) v xs p
  · exact ⟨p,le_rfl,Or.inl h⟩
  · change ¬ ∀ q ≤ p, Forces T φ v xs q → Forces T ψ v xs q at h
    push_neg at h
    obtain ⟨q,hq,hφ,hψ⟩ := h
    have hd := mt (forces_of_dense T ψ v xs q) hψ
    push_neg at hd
    obtain ⟨r,hr,hn⟩ := hd
    exact ⟨r,hr.trans hq,Or.inr ⟨forces_mono T φ v xs hr hφ,hn⟩⟩

theorem allDeciders_dense {T : Set (Name P)} {n} (φ : setLanguage.BoundedFormula α (n+1))
    (v : α → T) (xs : Fin n → T) (p : P) : ∃ q ≤ p, q ∈ allDeciders φ v xs := by
  classical
  by_cases h : Forces T (.all φ) v xs p
  · exact ⟨p,le_rfl,Or.inl h⟩
  · change ¬ ∀ a : T, Forces T φ v (Fin.snoc xs a) p at h
    obtain ⟨a,ha⟩ := not_forall.mp h
    have hd := mt (forces_of_dense T φ v (Fin.snoc xs a) p) ha
    push_neg at hd
    obtain ⟨q,hq,hn⟩ := hd
    exact ⟨q,hq,Or.inr ⟨a,hn⟩⟩

end SetFormula
end Forcing
