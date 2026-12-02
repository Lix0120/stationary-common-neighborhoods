import StationaryPH.Iteration.WeakModel
import StationaryPH.Iteration.HereditaryConditions
import StationaryPH.Levy.BoundedPower
import StationaryPH.Forcing.HereditaryUniverse
import StationaryPH.Threading.Paired

namespace Threading.Material
open Set Cardinal FirstOrder Levy Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {ν κ : Cardinal.{u}} {A : Type u} [AddCommGroup A] [Countable A]

/-- The choice of M and W = M[G,r] in Lemma 7.4. -/
theorem collapse_model (V₀ : ZFCMinus V) (pw : HasPowerSet V) (R : WeaklyCompactIn V κ)
    (hn : ν.IsRegular) (hu : ℵ₀ < ν) (hlt : ν < κ) (c : A ↪ ZFSet.{u}) (hc : ∀ a, c a ∈ ordinalSet κ) :
    let D := Levy.collapse V₀ ν (aleph0_pos.trans_le hn.1) (ordinalSet ν) (ordinalSet κ)
    let v := Approx.code (K := κ.ord.toType) (entryCoding c)
    ∀ (G : Set D.Condition) (r : Set (Approx κ.ord.toType A)), GenericOver V D.code G →
      let V₁ := extension V D.code G
      ZFSet.range v ∈ V₁ → GenericOver V₁ v r → extension V₁ v r = Set.univ →
      ∀ x, HasHereditarySizeLE κ x → ∀ y ∈ hereditarySets V₁ κ.ord.toType, ∀ z ∈ hereditarySets V κ.ord.toType,
      ∃ (B : WeakCompactModel V κ) (_ : PosetIn B.carrier.toSet D.code) (_ : PosetIn (extension B.carrier.toSet D.code G) v),
        let W := extension (extension B.carrier.toSet D.code G) v r
        z ∈ B.carrier ∧ y ∈ extension B.carrier.toSet D.code G ∧ x ∈ W ∧ ZFCMinus W ∧ ClosedOmega W ∧
        (∃ S : ZFSet.{u}, S.toSet = W ∧ Nonempty (κ.ord.toType ≃ Shrink.{u} S.toSet)) ∧
        ∃ e : W ↪ₑ[setLanguage] {t | HasHereditarySizeLE κ t}, ∀ a, (e a).1 = a.1 := by
  intro D v G r gen V₁ hR gr ambient x hx y hy z hz
  have νV := V₀.transitive R.mem (mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal ν) ((size_ordinalSet ν).trans_lt hlt))
  have carrier : D.carrier ∈ V := carrier_mem V₀ pw νV νV R.mem
  let p := D.posetIn V₀ carrier
  let W₁ := p.extension_zfc V₀ D.code_injective gen
  have succ := successor_in_extension V₀ hn.1 hlt R.mem carrier G gen
  have hκ : κ.IsRegular := (eq_succ_of_collapsed W₁.transitive hlt succ.2.1.1 succ.2.2.2) ▸ isRegular_succ hn.1
  letI := Cardinal.toTypeOrderBot (aleph0_pos.trans_le hκ.1).ne'
  have q := Approx.posetIn (entryCoding c) W₁ hR
  have hv : Function.Injective v := Approx.code_injective _
  have dis := Approx.distributive (A := A) hκ
  have cl := internallyClosed V₀ hn (ordinalSet ν) (ordinalSet κ)
  have nn : NoNewSequences V ν := noNewSequences_two_extensions V₀ p D.code_injective gen cl q hv gr dis νV R.mem hlt.le ambient
  have seq : HasOrdinalSequences V ν κ := fun δ hd f => nn δ hd (vertex κ ∘ f) _ R.mem (fun i => ZFSet.mem_range.2 ⟨f i,rfl⟩)
  have pow := boundedPower_hereditary V₀ pw R.strongLimit hκ hn hlt R.mem seq G gen
  have k₁ := ground_subset_extension V₀ (p.conditions ⊤) (gen.top_mem p) R.mem
  have nn₁ : NoNewSequences V₁ κ := fun δ hd f a ha hf =>
    q.sequence_mem_of_distributive W₁ hv gr dis k₁ δ hd f a ha hf (ambient.symm ▸ trivial)
  have hq := hereditary_conditions W₁ hκ (hu.trans hlt) k₁ nn₁ pow (fun _ hm hb => mem_boundedPower.2 ⟨hm,hb⟩) c hc
  have hp := hereditary_conditions_in V₀ R.strongLimit hκ hlt R.mem carrier (fun p hp => (mem_carrier.1 hp).2)
  have eq : hereditarySets (extension V₁ v r) κ.ord.toType = {t | HasHereditarySizeLE κ t} := by
    rw [ambient,hereditarySets_univ]
  obtain ⟨B,pM,qM,bz,by',bx,model,closed,⟨S,_,hS,f,_⟩,emb⟩ :=
    R.weakModel_two_extensions V₀ hκ.1 hu νV hlt.le p D.code_injective gen cl q hv gr dis ambient
      (D.range_code.symm ▸ hp) hq hz hy ((Set.ext_iff.1 eq x).2 hx)
  exact ⟨B,pM,qM,bz,by',bx,model,closed,⟨S,hS,⟨f⟩⟩,by rwa [← eq]⟩

end
end Threading.Material
