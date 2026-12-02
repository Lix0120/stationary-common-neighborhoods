import StationaryPH.Iteration.ModelSelection
import StationaryPH.Forcing.SeedComplete

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {κ μ : Cardinal.{u}} {P Q : Type u}
variable [Preorder P] [OrderTop P] [Preorder Q] [OrderTop Q]
variable {w : P → ZFSet.{u}} {v : Q → ZFSet.{u}} {G : Set P} {H : Set Q}

/-- The κ-enumeration of the weak model after each of the two extensions, in the extension of V at the same stage. -/
theorem WeakCompactModel.enumeration_two_extensions (B : WeakCompactModel V κ) (V₀ : ZFCMinus V)
    (p : PosetIn V w) (hw : Function.Injective w) (g : GenericOver V w G)
    (q : PosetIn (extension V w G) v) (hv : Function.Injective v) (h : GenericOver (extension V w G) v H)
    (pM : PosetIn B.carrier.toSet w) (qM : PosetIn (extension B.carrier.toSet w G) v) :
    ∃ S ∈ extension (extension V w G) v H, S.toSet = extension (extension B.carrier.toSet w G) v H ∧
      ∃ f : κ.ord.toType ≃ Shrink.{u} S.toSet, graph (vertex κ) (groundElement S ∘ f) ∈ extension (extension V w G) v H := by
  have gM := g.of_subset (show B.carrier.toSet ⊆ V from fun _ ht => V₀.transitive B.mem_ground ht)
  let V₁ := p.extension_zfc V₀ hw g
  obtain ⟨s,hs,eqS⟩ := materialExtension V₀ B.mem_ground p hw g
  obtain ⟨f,hf⟩ := B.cardinality
  obtain ⟨f',hf'⟩ := extension_enumeration V₀ B.mem_ground B.model B.kappa_mem f hf p pM hw g hs eqS
  have m' : ZFCMinus s.toSet := eqS.symm ▸ pM.extension_zfc B.model hw gM
  have k' : kappaSet κ ∈ s.toSet := eqS.symm ▸ ground_subset_extension B.model (pM.conditions ⊤) (gM.top_mem pM) B.kappa_mem
  obtain ⟨S,hS,hEq⟩ := materialExtension V₁ hs q hv h
  refine ⟨S,hS,hEq.trans (congrArg (fun T => extension T v H) eqS),?_⟩
  exact extension_enumeration V₁ hs m' k' f' hf' q (eqS.symm ▸ qM) hv h hS hEq

/-- The size, closure, and elementary submodel assertions on W in Lemma 7.4. -/
theorem WeaklyCompactIn.weakModel_two_extensions (R : WeaklyCompactIn V κ) (V₀ : ZFCMinus V)
    (hk : ℵ₀ ≤ κ) (hu : ℵ₀ < μ) (hm : ordinalSet μ ∈ V) (hlt : μ ≤ κ)
    (p : PosetIn V w) (hw : Function.Injective w) (g : GenericOver V w G) (cl : InternallyClosed V w μ)
    (q : PosetIn (extension V w G) v) (hv : Function.Injective v) (h : GenericOver (extension V w G) v H)
    (dis : Descent.Distributive κ Q) (ambient : extension (extension V w G) v H = Set.univ)
    (hp : ZFSet.range w ∈ hereditarySets V κ.ord.toType) (hq : ZFSet.range v ∈ hereditarySets (extension V w G) κ.ord.toType)
    {z y x : ZFSet.{u}} (hz : z ∈ hereditarySets V κ.ord.toType) (hy : y ∈ hereditarySets (extension V w G) κ.ord.toType)
    (hx : x ∈ hereditarySets (extension (extension V w G) v H) κ.ord.toType) :
    ∃ (B : WeakCompactModel V κ) (_ : PosetIn B.carrier.toSet w) (_ : PosetIn (extension B.carrier.toSet w G) v),
      let W := extension (extension B.carrier.toSet w G) v H
      z ∈ B.carrier ∧ y ∈ extension B.carrier.toSet w G ∧ x ∈ W ∧ ZFCMinus W ∧ ClosedOmega W ∧
      (∃ S ∈ extension (extension V w G) v H, S.toSet = W ∧
        ∃ f : κ.ord.toType ≃ Shrink.{u} S.toSet, graph (vertex κ) (groundElement S ∘ f) ∈ extension (extension V w G) v H) ∧
      ∃ e : W ↪ₑ[setLanguage] hereditarySets (extension (extension V w G) v H) κ.ord.toType, ∀ a, (e a).1 = a.1 := by
  obtain ⟨B,pM,qM,bz,by',bx,emb⟩ := R.select_two_extensions V₀ hk p hw g q hv h hp hq hz hy hx
  have sub : B.carrier.toSet ⊆ V := fun _ ht => V₀.transitive B.mem_ground ht
  have gM := g.of_subset sub
  let W₁ := pM.extension_zfc B.model hw gM
  have sub₁ : extension B.carrier.toSet w G ⊆ extension V w G := fun _ ⟨τ,hτ,hv⟩ => ⟨τ,sub hτ,hv⟩
  have hM := h.of_subset sub₁
  have nn := noNewSequences_two_extensions V₀ p hw g cl q hv h dis hm R.mem hlt ambient
  have cb : ClosedSequences B.carrier.toSet μ := closedSequences_of_noNew
    (fun δ hd => B.closed δ (hd.trans_le (ord_le_ord.2 hlt))) nn ⟨_,B.mem_ground,fun _ h => h⟩
  have c₁ := closedSequences_extension B.model (pM.conditions ⊤) (gM.top_mem pM) cb
  have c₂ := closedSequences_extension W₁ (qM.conditions ⊤) (hM.top_mem qM) c₁
  exact ⟨B,pM,qM,bz,by',bx,qM.extension_zfc W₁ hv hM,closedOmega_of_closedSequences hu c₂,
    B.enumeration_two_extensions V₀ p hw g q hv h pM qM,emb⟩

end
end Levy
