import StationaryPH.Forcing.NameCodes

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section

private def changeClass {M N : Set ZFSet.{u}} (h : M = N) : M ↪ₑ[setLanguage] N := by
  subst N
  exact Language.ElementaryEmbedding.refl setLanguage M

private theorem changeClass_val {M N : Set ZFSet.{u}} (h : M = N) (x : M) : (changeClass h x).val = x.val := by
  subst N; rfl

namespace PosetIn
variable {P R : Type u} [Preorder P] [Preorder R] {M N : Set ZFSet.{u}} {w : P → ZFSet.{u}} {v : R → ZFSet.{u}}
    (m : PosetIn M w) (n : PosetIn N v) (j : M ↪ₑ[setLanguage] N)
    (hM : SeparationReplacement M) (hN : SetFormula.Transitive N) (hω : ClosedOmega M)
    (hcarrier : (j ⟨ZFSet.range w,m.carrier⟩).val = ZFSet.range v)

/-- The target forcing name with code j(τ). -/
def imageName (a : internalNames M w) : internalNames N v :=
  Classical.choose (m.image_is_name j hM hN hω hcarrier a)

omit [Preorder R] in
theorem imageName_code (a : internalNames M w) :
    (m.imageName j hM hN hω hcarrier a).1.code v = (j ⟨a.1.code w,a.2⟩).1 :=
  Classical.choose_spec (m.image_is_name j hM hN hω hcarrier a)

variable (e : P → R) (he : ∀ p, (j ⟨w p,m.conditions p⟩).1 = v (e p))
    (horder : (j ⟨orderCode w,m.order⟩).1 = orderCode v)
    (hdef : ∀ {k} (φ : Fml (Fin k)), ∃ ψ, DefinesForcing m φ ψ ∧ DefinesForcing n φ ψ)
    {G : Set P} {H : Set R} (gG : FormulaGeneric (internalNames M w) G) (gH : FormulaGeneric (internalNames N v) H)
    (hg : ∀ p ∈ G, e p ∈ H)

include he horder hdef in
private theorem image_preserves :
    FormulaGeneric.PreservesForcing e (m.imageName j hM hN hω hcarrier) :=
  m.preservesForcing n j e _ he (fun a => (m.imageName_code j hM hN hω hcarrier a).symm) hcarrier horder hdef

/-- The elementary lift j* : M[G] → N[H] for j''G ⊆ H and the common
definitions of the forcing relation for P and j(P). -/
def lift : extension M w G ↪ₑ[setLanguage] extension N v H :=
  (changeClass (interpretations_eq_extension N v H)).comp
    ((gG.lift gH hg (m.image_preserves n j hM hN hω hcarrier e he horder hdef)).comp
      (changeClass (interpretations_eq_extension M w G).symm))

/-- The value of the lift at τ_G is j(τ)_H, for every representative τ. -/
theorem lift_val (a : internalNames M w) :
    (m.lift n j hM hN hω hcarrier e he horder hdef gG gH hg
      ⟨a.1.val G,⟨a.1,a.2,rfl⟩⟩).1 = (m.imageName j hM hN hω hcarrier a).1.val H := by
  let x : extension M w G := ⟨a.1.val G,⟨a.1,a.2,rfl⟩⟩
  have h := gG.lift_interpret gH hg (m.image_preserves n j hM hN hω hcarrier e he horder hdef) a
  let hM' := (interpretations_eq_extension M w G).symm
  have hx : changeClass hM' x = interpret _ G a := Subtype.ext (changeClass_val hM' x)
  exact (changeClass_val _ _).trans (congrArg Subtype.val ((congrArg _ hx).trans h))

end PosetIn
end
end Forcing.SetFormula
