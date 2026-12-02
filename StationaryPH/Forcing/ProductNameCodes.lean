import StationaryPH.Forcing.NameRecursion
import StationaryPH.Forcing.SeedLift

namespace Forcing
open Set Extraction.InternalSets SetFormula
universe u v
noncomputable section
variable {P Q R : Type u}

def unorderedPairCode (t a b : ZFSet.{u}) : ZFSet.{u} := {ZFSet.pair a t,ZFSet.pair b t}

theorem Name.unorderedPair_code [Top P] (w : P → ZFSet.{u}) (a b : Name P) :
    (unorderedPair a b).code w = unorderedPairCode (w ⊤) (a.code w) (b.code w) := by
  apply ZFSet.ext; intro z
  rw [unorderedPair,code,ZFSet.mem_range,unorderedPairCode,ZFSet.mem_pair]
  constructor
  · rintro ⟨⟨p⟩,rfl⟩; cases p <;> simp
  · rintro (rfl|rfl)
    · exact ⟨⟨false⟩,rfl⟩
    · exact ⟨⟨true⟩,rfl⟩

def orderedPairCode (t a b : ZFSet.{u}) : ZFSet.{u} :=
  unorderedPairCode t (unorderedPairCode t a a) (unorderedPairCode t a b)

theorem Name.orderedPair_code [Top P] (w : P → ZFSet.{u}) (a b : Name P) :
    (orderedPair a b).code w = orderedPairCode (w ⊤) (a.code w) (b.code w) := by
  simp only [orderedPair,unorderedPair_code,orderedPairCode]

private def upairCodeOp {M : Set ZFSet.{u}} (hM : ZFCMinus M) {t : ZFSet.{u}} (ht : t ∈ M)
    {f g : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} (F : DefinableOperation M f) (G : DefinableOperation M g) :
    DefinableOperation M (fun x y => unorderedPairCode t (f x y) (g x y)) :=
  (DefinableOperation.ofFormula (upairOperation hM)).comp
    ((DefinableOperation.ofFormula (pairOperation hM)).comp F (.constant ht))
    ((DefinableOperation.ofFormula (pairOperation hM)).comp G (.constant ht))

private def checkOp [Top P] {M : Set ZFSet.{u}} (hM : ZFCMinus M) (w : P → ZFSet.{u}) (ht : w ⊤ ∈ M) :
    DefinableOperation M (fun x _ => (check x).code w) where
  Param := Unit
  params := fun _ => ⟨w ⊤,ht⟩
  formula := isCheck (Sum.inl ()) (Sum.inr (Sum.inr (Sum.inl ()))) (Sum.inr (Sum.inr (Sum.inr ())))
  realizes := fun _ _ _ => realize_isCheck_iff hM _ _ _ _ w rfl
  closed := fun h _ => hM.checkCode_mem w ht h

private def productTag [Top P] (w : P → ZFSet.{u}) (π : ZFSet.{u}) (p c : ZFSet.{u}) : ZFSet.{u} :=
  let v := valueAt π (secondCoord p)
  ZFSet.pair (orderedPairCode (w ⊤) c ((check (secondCoord v)).code w)) (firstCoord v)

private def productTagOp [Top P] {M : Set ZFSet.{u}} (hM : ZFCMinus M) (w : P → ZFSet.{u}) (ht : w ⊤ ∈ M)
    {π : ZFSet.{u}} (hπ : π ∈ M) : DefinableOperation M (productTag w π) :=
  let fst := DefinableOperation.ofFormula (coordOperation hM false)
  let snd := DefinableOperation.ofFormula (coordOperation hM true)
  let ev := DefinableOperation.ofFormula (⟨fun z r a => isValue z r a, realize_isValue hM.transitive,
    valueAt_mem_model hM.separationReplacement⟩ : OperationFormula M valueAt)
  let pair := DefinableOperation.ofFormula (pairOperation hM)
  let v := ev.comp (.constant hπ) (snd.comp .left .left)
  let q := (checkOp hM w ht).comp (snd.comp v v) .left
  pair.comp (upairCodeOp hM ht (upairCodeOp hM ht .right .right) (upairCodeOp hM ht .right q)) (fst.comp v v)

theorem Name.sectionCode_mem [Top P] {M : Set ZFSet.{u}} (hM : ZFCMinus M) (w : P → ZFSet.{u}) (ht : w ⊤ ∈ M)
    (v : Q → ZFSet.{u}) (r : R → ZFSet.{u}) (hr : Function.Injective r) (π : R → P × Q)
    (hπ : graph r (prodCode w v ∘ π) ∈ M) (σ : Name R) (hσ : σ.code r ∈ M) :
    (σ.sectionCodeName π v).code w ∈ M := by
  let Γ := graph r (prodCode w v ∘ π)
  have he (a : Name R) : (a.sectionCodeName π v).code w = nameRecursion r (productTag w Γ) a := by
    induction a with
    | mk I c s ih =>
      rw [sectionCodeName,code,nameRecursion]
      congr 1; funext i
      simp only [orderedPair_code,ih,productTag,Γ,secondCoord_pair,valueAt_graph hr,Function.comp_apply,
        prodCode,firstCoord_pair]
  exact (he σ).symm ▸ (productTagOp hM w ht hπ).nameRecursion_mem hM r σ hσ

namespace ProductLift
variable {κ : Cardinal.{u}} {M N : Set ZFSet.{u}} {L : Type v}
    [Preorder P] [OrderTop P] [Preorder Q] [OrderTop Q] [Preorder R] [OrderTop R] (D : ProductLift κ M N L P Q R)

/-- For every A in the algebra the Q-name j(τ)_G is in N[G]. -/
theorem tailName_code_mem (v : Q → ZFSet.{u}) (ht : D.w ⊤ ∈ N) (hr : Function.Injective D.r)
    (hπ : graph D.r (prodCode D.w v ∘ D.π) ∈ N) (a : D.algebra) :
    (D.tailName a).code v ∈ extension N D.w D.G := by
  unfold tailName
  apply Name.sectionCode_mem_extension D.π v D.w D.G D.topG
  apply Name.sectionCode_mem D.target D.w ht v D.r hr D.π hπ
  exact (fun s : internalNames N D.r => (show s.1.code D.r ∈ N from s.2)) _

end ProductLift
end
end Forcing
