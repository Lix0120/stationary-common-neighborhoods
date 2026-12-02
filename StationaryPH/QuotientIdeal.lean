import StationaryPH.Extraction.Cardinal
import Mathlib.Order.BooleanSubalgebra
import Mathlib.Order.Ideal
import Mathlib.Order.Antisymmetrization

namespace Extraction

open Set Cardinal

universe u v

namespace IdealQuotient

variable {A : Type u} [BooleanAlgebra A]

/-- The preorder on representatives of the quotient by `I`. -/
def Repr (_I : Order.Ideal A) := A

instance (I : Order.Ideal A) : Preorder (Repr I) where
  le a b := (a \ b : A) ∈ I
  le_refl a := by change (a \ a : A) ∈ I; rw [sdiff_self]; exact I.bot_mem
  le_trans a b c h k := I.lower (sdiff_triangle (α := A) a b c) (I.sup_mem h k)

/-- The ordered quotient `A/I`. -/
abbrev Carrier (I : Order.Ideal A) := Antisymmetrization (Repr I) (· ≤ ·)

def mk (I : Order.Ideal A) (a : A) : Carrier I := toAntisymmetrization (α := Repr I) (· ≤ ·) a

theorem mk_le_iff (I : Order.Ideal A) (a b : A) : mk I a ≤ mk I b ↔ a \ b ∈ I := Iff.rfl

theorem mk_mono (I : Order.Ideal A) : Monotone (mk I) := by
  intro a b hab
  exact (mk_le_iff I a b).2 (sdiff_eq_bot_iff.mpr hab ▸ I.bot_mem)

theorem mk_eq_bot_iff (I : Order.Ideal A) (a : A) : mk I a = mk I ⊥ ↔ a ∈ I := by
  constructor
  · intro h
    simpa using (mk_le_iff I _ _).mp h.le
  · intro h
    exact le_antisymm ((mk_le_iff I _ _).mpr (by simpa using h)) (mk_mono I bot_le)

theorem mk_surjective (I : Order.Ideal A) : Function.Surjective (mk I) :=
  fun q => ⟨ofAntisymmetrization (α := Repr I) (· ≤ ·) q, toAntisymmetrization_ofAntisymmetrization (α := Repr I) (· ≤ ·) q⟩

end IdealQuotient

/-- Lower bounds in `D` for descending chains of nonzero ordinal length less than `μ`. -/
def ClosedBelow (μ : Cardinal.{u}) {P : Type v} [Preorder P] (D : Set P) : Prop :=
  ∀ (δ : Ordinal.{u}), 0 < δ → δ < μ.ord → ∀ f : δ.toType → P,
    Antitone f → (∀ ξ, f ξ ∈ D) → ∃ p ∈ D, ∀ ξ, p ≤ f ξ

variable {V : Type u} (A : BooleanSubalgebra (Set V))

/-- Closure of a Boolean algebra of sets and its ideal under unions of size less than `μ`. -/
structure CompleteOn (I : Order.Ideal A) (μ : Cardinal.{u}) : Prop where
  union_mem : ∀ (J : Type u), #J < μ → ∀ f : J → A, (⋃ j, (f j).1) ∈ A
  null_union : ∀ (J : Type u) (hs : #J < μ) (f : J → A), (∀ j, f j ∈ I) →
    (⟨⋃ j, (f j).1, union_mem J hs f⟩ : A) ∈ I

/-- Lemma 5.1. The Boolean embedding is used as a bottom-preserving order embedding. -/
theorem closedDense_of_quotient {μ : Cardinal.{u}} (I : Order.Ideal A) (hc : CompleteOn A I μ)
    {P : Type v} [PartialOrder P] [OrderBot P] (φ : IdealQuotient.Carrier I ↪o P)
    (hbot : φ (IdealQuotient.mk I ⊥) = ⊥) (E : Set P)
    (hpos : ∀ e ∈ E, e ≠ ⊥) (hd : ∀ p : P, p ≠ ⊥ → ∃ e ∈ E, e ≤ p)
    (hclosed : ClosedBelow μ E) (hrange : E ⊆ range φ) :
    let D := {a : A | a ∉ I ∧ φ (IdealQuotient.mk I a) ∈ E}
    (∀ a : A, a ∉ I → ∃ d ∈ D, d ≤ a) ∧ ClosedBelow μ D := by
  classical
  let η := IdealQuotient.mk I
  have pos (a : A) : φ (η a) ≠ ⊥ ↔ a ∉ I := by
    rw [← hbot, φ.injective.ne_iff]
    exact not_congr (IdealQuotient.mk_eq_bot_iff I a)
  have repr (e : P) (he : e ∈ E) : ∃ b : A, φ (η b) = e := by
    obtain ⟨q, rfl⟩ := hrange he
    obtain ⟨b, rfl⟩ := IdealQuotient.mk_surjective I q
    exact ⟨b, rfl⟩
  constructor
  · intro a ha
    obtain ⟨e, he, hea⟩ := hd _ ((pos a).2 ha)
    obtain ⟨b, rfl⟩ := repr e he
    have h : η (a ⊓ b) = η b := by
      refine le_antisymm (IdealQuotient.mk_mono I inf_le_right) ?_
      exact (IdealQuotient.mk_le_iff I _ _).mpr (by
        rw [sdiff_inf_self_right]
        exact (IdealQuotient.mk_le_iff I _ _).mp (φ.le_iff_le.mp hea))
    exact ⟨a ⊓ b, ⟨(pos _).1 (h ▸ hpos _ he), (show φ (η (a ⊓ b)) ∈ E by rwa [h])⟩, inf_le_left⟩
  · intro δ hδ hμ f hf hD
    have hs : #δ.toType < μ := by
      rw [Cardinal.mk_toType, ← Cardinal.lt_ord]
      exact hμ
    obtain ⟨e, he, hef⟩ := hclosed δ hδ hμ (fun ξ => φ (η (f ξ)))
      (fun _ _ h => φ.monotone (IdealQuotient.mk_mono I (hf h))) (fun ξ => (hD ξ).2)
    obtain ⟨b, rfl⟩ := repr e he
    let g (ξ : δ.toType) : A := b \ f ξ
    let U : A := ⟨⋃ ξ, (g ξ).1, hc.union_mem _ hs g⟩
    have hU : U ∈ I := hc.null_union _ hs g fun ξ =>
      (IdealQuotient.mk_le_iff I _ _).mp (φ.le_iff_le.mp (hef ξ))
    let d := b \ U
    have hdb : η d = η b := by
      refine le_antisymm (IdealQuotient.mk_mono I sdiff_le) ?_
      exact (IdealQuotient.mk_le_iff I _ _).mpr (I.lower (by
        intro x hx
        exact Classical.byContradiction fun hn => hx.2 ⟨hx.1, hn⟩) hU)
    refine ⟨d, ⟨(pos d).1 (hdb ▸ hpos _ he), (show φ (η d) ∈ E by rwa [hdb])⟩, ?_⟩
    intro ξ x hx
    by_contra hxf
    exact hx.2 (mem_iUnion.mpr ⟨ξ, hx.1, hxf⟩)

end Extraction
