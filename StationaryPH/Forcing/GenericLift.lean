import StationaryPH.Forcing.WeakModelNames

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {M N : Set ZFSet.{u}} {P R : Type u}

/-- An elementary lift between the generic extensions and its values on names. -/
structure GenericLift (j : M ↪ₑ[setLanguage] N) (w : P → ZFSet.{u}) (v : R → ZFSet.{u})
    (G : Set P) (H : Set R) where
  embedding : extension M w G ↪ₑ[setLanguage] extension N v H
  val : ∀ (a : internalNames M w) (b : Name R), b.code v = (j ⟨a.1.code w,a.2⟩).1 →
    (embedding ⟨a.1.val G,⟨a.1,a.2,rfl⟩⟩).1 = b.val H

namespace GenericLift
private def congrClass {A B : Set ZFSet.{u}} (h : A = B) : A ≃[setLanguage] B := by
  subst B; exact Language.Equiv.refl setLanguage A
private theorem congrClass_val {A B : Set ZFSet.{u}} (h : A = B) (a : A) : (congrClass h a).1 = a.1 := by
  subst B; rfl

/-- The lifting criterion for weak models from the common definitions of forcing and j''G ⊆ H. -/
def ofDefinability [Preorder P] [Preorder R] {w : P → ZFSet.{u}} {v : R → ZFSet.{u}}
    (m : PosetIn M w) (n : PosetIn N v) (j : M ↪ₑ[setLanguage] N) (hM : ZFCMinus M) (hN : Transitive N)
    (hc : (j ⟨ZFSet.range w,m.carrier⟩).1 = ZFSet.range v)
    (e : P → R) (he : ∀ p, (j ⟨w p,m.conditions p⟩).1 = v (e p))
    (ho : (j ⟨orderCode w,m.order⟩).1 = orderCode v) (hv : Function.Injective v)
    (hd : ∀ {k} (φ : Fml (Fin k)), ∃ ψ, DefinesForcing m φ ψ ∧ DefinesForcing n φ ψ)
    {G : Set P} {H : Set R} (gG : FormulaGeneric (internalNames M w) G) (gH : FormulaGeneric (internalNames N v) H)
    (hg : ∀ p ∈ G, e p ∈ H) : GenericLift j w v G H := by
  let f (a : internalNames M w) := Classical.choose (m.image_is_name_of_collection j hM hN hc a)
  have hf (a : internalNames M w) : (f a).1.code v = (j ⟨a.1.code w,a.2⟩).1 :=
    Classical.choose_spec (m.image_is_name_of_collection j hM hN hc a)
  have hforce : FormulaGeneric.PreservesForcing e f := fun {k} φ a p hp =>
    m.preservesForcing n j e f he (fun a => (hf a).symm) hc ho hd φ a p hp
  let l := gG.lift gH hg hforce
  let s := (interpretations_eq_extension M w G).symm
  let t := interpretations_eq_extension N v H
  let J := (congrClass t).toElementaryEmbedding.comp (l.comp (congrClass s).toElementaryEmbedding)
  refine ⟨J,?_⟩
  intro a b hb
  let x : extension M w G := ⟨a.1.val G,a.1,a.2,rfl⟩
  have hx : congrClass s x = interpret _ G a := Subtype.ext (congrClass_val s x)
  exact (congrClass_val t _).trans ((congrArg (fun c => (l c).1) hx).trans
    ((congrArg Subtype.val (gG.lift_interpret gH hg hforce a)).trans (Name.val_eq_of_code_eq v hv H ((hf a).trans hb.symm))))

variable [Top P] [Top R] {j : M ↪ₑ[setLanguage] N} {w : P → ZFSet.{u}} {v : R → ZFSet.{u}}
    {G : Set P} {H : Set R} (J : GenericLift j w v G H) (hM : ZFCMinus M) (hN : ZFCMinus N)
    (ht : w ⊤ ∈ M) (hjt : (j ⟨w ⊤,ht⟩).1 = v ⊤) (hg : ⊤ ∈ G) (hh : ⊤ ∈ H)

include hM hN ht hjt hg hh

/-- Every elementary lift given by valuation extends its ground embedding. -/
theorem ground (a : M) (ha : a.1 ∈ extension M w G) : (J.embedding ⟨a.1,ha⟩).1 = (j a).1 := by
  let τ : internalNames M w := ⟨check a.1,hM.checkCode_mem w ht a.2⟩
  have he := J.val τ (check (j a).1) (map_check hM hN.transitive j w v ht hjt a).symm
  have hx : (⟨a.1,ha⟩ : extension M w G) = ⟨τ.1.val G,τ.1,τ.2,rfl⟩ := Subtype.ext (val_check hg a.1).symm
  exact (congrArg (fun z => (J.embedding z).1) hx).trans (he.trans (val_check hh (j a).1))

theorem generic (hd : ZFSet.range w ∈ M) (hjd : (j ⟨_,hd⟩).1 = ZFSet.range v)
    (hG : subsetCode w G ∈ extension M w G) : (J.embedding ⟨subsetCode w G,hG⟩).1 = subsetCode v H := by
  let τ : internalNames M w := ⟨genericTags.toName w,hM.genericCode_mem w ht hd⟩
  have he := J.val τ (genericTags.toName v) (map_genericName hM hN j w v ht hjt hd hjd).symm
  have hx : (⟨subsetCode w G,hG⟩ : extension M w G) = ⟨τ.1.val G,τ.1,τ.2,rfl⟩ := Subtype.ext (val_generic w G hg).symm
  exact (congrArg (fun z => (J.embedding z).1) hx).trans (he.trans (val_generic v H hh))

end GenericLift
end
end Forcing.SetFormula
