import StationaryPH.Coherence.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.Abel

/-! The one- and two-families in §7, with their original rows. -/

namespace Threading

open Set Filter
universe u v
variable {K : Type u} [LinearOrder K] {A : Type v} [AddCommGroup A] {D E : Set K}

abbrev Row (a : K) (A : Type v) := Iio a → A
abbrev One (D : Set K) (A : Type v) := (a : D) → Row a.val A
abbrev Two (D : Set K) (A : Type v) := (a b : D) → a.val < b.val → Row a.val A

/-- Restriction of a row to a smaller initial segment. -/
def res {a b : K} (h : a ≤ b) (f : Row b A) : Row a A := fun x => f ⟨x.val,x.prop.trans_le h⟩

abbrev rowClass {a : K} (f : Row a A) : Germ (cofinite : Filter (Iio a)) A := Germ.ofFun f

omit [AddCommGroup A] in
/-- Equality of row classes is equality modulo a finite set of coordinates. -/
theorem rowClass_eq_iff {a : K} (f g : Row a A) : rowClass f = rowClass g ↔ {x | f x ≠ g x}.Finite :=
  Germ.coe_eq.trans eventually_cofinite

omit [AddCommGroup A] in
theorem res_congr {a b : K} (h : a ≤ b) {f g : Row b A} (hf : rowClass f = rowClass g) :
    rowClass (res h f) = rowClass (res h g) := by
  let inc (x : Iio a) : Iio b := ⟨x.val,x.prop.trans_le h⟩
  have hi : Function.Injective inc := fun _ _ he => Subtype.ext (congrArg (fun x : Iio b => x.val) he)
  exact Germ.coe_eq.mpr (hi.tendsto_cofinite.eventually (Germ.coe_eq.mp hf))

@[simp] theorem rowClass_zero (a : K) : rowClass (0 : Row a A) = 0 := rfl
@[simp] theorem rowClass_add {a : K} (f g : Row a A) : rowClass (f+g) = rowClass f + rowClass g := rfl
@[simp] theorem rowClass_neg {a : K} (f : Row a A) : rowClass (-f) = -rowClass f := rfl
@[simp] theorem res_add {a b : K} (h : a ≤ b) (f g : Row b A) : res h (f+g) = res h f + res h g := rfl
@[simp] theorem res_neg {a b : K} (h : a ≤ b) (f : Row b A) : res h (-f) = -res h f := rfl
@[simp] theorem res_zero {a b : K} (h : a ≤ b) : res h (0 : Row b A) = 0 := rfl
omit [AddCommGroup A] in
@[simp] theorem res_res {a b c : K} (h : a ≤ b) (k : b ≤ c) (f : Row c A) : res h (res k f) = res (h.trans k) f := rfl

def restrictOne (h : D ⊆ E) (Ψ : One E A) : One D A := fun a => Ψ ⟨a.val,h a.prop⟩
def restrictTwo (h : D ⊆ E) (Φ : Two E A) : Two D A := fun a b hab => Φ ⟨a.val,h a.prop⟩ ⟨b.val,h b.prop⟩ hab

def OneCoherent (Ψ : One D A) := ∀ (a b : D) (hab : a.val < b.val),
  rowClass (res hab.le (Ψ b)) = rowClass (Ψ a)

def TwoCoherent (Φ : Two D A) := ∀ (a b c : D) (hab : a.val < b.val) (hbc : b.val < c.val),
  rowClass (Φ a c (hab.trans hbc)) = rowClass (res hab.le (Φ b c hbc)) + rowClass (Φ a b hab)

def Trivializes (Φ : Two D A) (Ψ : One D A) := ∀ (a b : D) (hab : a.val < b.val),
  rowClass (Φ a b hab) = rowClass (res hab.le (Ψ b)) - rowClass (Ψ a)

theorem Trivializes.coherent {Φ : Two D A} {Ψ : One D A} (h : Trivializes Φ Ψ) : TwoCoherent Φ := by
  intro a b c hab hbc
  have hb : rowClass (Φ b c hbc) = rowClass (res hbc.le (Ψ c) - Ψ b) := h b c hbc
  have hc := res_congr hab.le hb
  change rowClass (res hab.le (Φ b c hbc)) = rowClass (res (hab.le.trans hbc.le) (Ψ c)) - rowClass (res hab.le (Ψ b)) at hc
  rw [h a c (hab.trans hbc),hc,h a b hab]
  abel

end Threading
