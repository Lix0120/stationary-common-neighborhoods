import StationaryPH.Iteration.IntrinsicCollapseTransfer
import StationaryPH.Iteration.InternalDistributivity
import StationaryPH.Iteration.CollapseModel

namespace Threading.Material
open Set Cardinal FirstOrder Levy Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V M : Set ZFSet.{u}} {ν κ : Cardinal.{u}} {A : Type u} [AddCommGroup A]

/-- Forcing with the approximations in M gives a generic filter for the full approximation order. -/
theorem intrinsic_generic_transfer (W : ZFCMinus M) (pw : HasPowerSet M) (hr : κ.IsRegular)
    (hu : ℵ₀ < κ) (kM : ordinalSet κ ∈ M) (c : A ↪ ZFSet.{u})
    (coeff : ZFSet.range c ∈ M) (subM : groupSub c ∈ M) (r : Set (InternalApprox (κ := κ) M c)) :
    let w := Approx.code (K := κ.ord.toType) (entryCoding c)
    let v := fun p : InternalApprox (κ := κ) M c => w p.1
    GenericOver M v r → extension M v r = Set.univ →
      NoNewSequences M κ ∧ ZFSet.range w ∈ M ∧ GenericOver M w (Subtype.val '' r) ∧
        ∀ T : Set ZFSet.{u}, extension T v r = extension T w (Subtype.val '' r) := by
  intro w v gen ambient
  have rc := internalCarrier_mem W pw kM c coeff subM
  have nn := internalApprox_noNewSequences W hr kM c coeff subM rc r gen ambient
  exact ⟨nn,approximation_transfer W hu kM c coeff rc nn r gen⟩

/-- The two presentations of the second forcing over the Lévy extension have the same extension. -/
theorem intrinsic_collapse_generic (V₀ : ZFCMinus V) (pw : HasPowerSet V) (hn : ν.IsRegular)
    (hlt : ν < κ) (kV : ordinalSet κ ∈ V) (c : A ↪ ZFSet.{u})
    (coeff : ZFSet.range c ∈ V) (subV : groupSub c ∈ V) :
    let D := Levy.collapse V₀ ν (aleph0_pos.trans_le hn.1) (ordinalSet ν) (ordinalSet κ)
    let w := Approx.code (K := κ.ord.toType) (entryCoding c)
    ∀ G : Set D.Condition, GenericOver V D.code G →
      let V₁ := extension V D.code G
      let v := fun p : InternalApprox (κ := κ) V₁ c => w p.1
      ∀ r : Set (InternalApprox (κ := κ) V₁ c), GenericOver V₁ v r → extension V₁ v r = Set.univ →
        NoNewSequences V₁ κ ∧ ZFSet.range w ∈ V₁ ∧ GenericOver V₁ w (Subtype.val '' r) ∧
        (∀ T : Set ZFSet.{u}, extension T v r = extension T w (Subtype.val '' r)) ∧
        extension V₁ w (Subtype.val '' r) = Set.univ := by
  intro D w G gen V₁ v r gr ambient
  have νV := V₀.transitive kV (mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal ν) ((size_ordinalSet ν).trans_lt hlt))
  have carrier : D.carrier ∈ V := carrier_mem V₀ pw νV νV kV
  let p := D.posetIn V₀ carrier
  let W := p.extension_zfc V₀ D.code_injective gen
  have ground := ground_subset_extension V₀ (p.conditions ⊤) (gen.top_mem p)
  have succ := successor_in_extension V₀ hn.1 hlt kV carrier G gen
  have hr : κ.IsRegular := (eq_succ_of_collapsed W.transitive hlt succ.2.1.1 succ.2.2.2) ▸ isRegular_succ hn.1
  obtain ⟨nn,rc,gf,eq⟩ := intrinsic_generic_transfer W (extension_powerSet V₀ pw p D.code_injective gen)
    hr (hn.1.trans_lt hlt) (ground kV) c (ground coeff) (ground subV) r gr ambient
  exact ⟨nn,rc,gf,eq,(eq V₁).symm.trans ambient⟩

/-- Lemma 7.4 for the forcing of approximations computed in V[G]. -/
theorem intrinsic_collapse_model [Countable A] (V₀ : ZFCMinus V) (pw : HasPowerSet V)
    (R : WeaklyCompactIn V κ) (hn : ν.IsRegular) (hu : ℵ₀ < ν) (hlt : ν < κ) (c : A ↪ ZFSet.{u})
    (hc : ∀ a, c a ∈ ordinalSet κ) (coeff : ZFSet.range c ∈ V) (subV : groupSub c ∈ V) :
    let D := Levy.collapse V₀ ν (aleph0_pos.trans_le hn.1) (ordinalSet ν) (ordinalSet κ)
    let w := Approx.code (K := κ.ord.toType) (entryCoding c)
    ∀ G : Set D.Condition, GenericOver V D.code G →
      let V₁ := extension V D.code G
      let v := fun p : InternalApprox (κ := κ) V₁ c => w p.1
      ∀ r : Set (InternalApprox (κ := κ) V₁ c), GenericOver V₁ v r → extension V₁ v r = Set.univ →
      ∀ x, HasHereditarySizeLE κ x → ∀ y ∈ hereditarySets V₁ κ.ord.toType, ∀ z ∈ hereditarySets V κ.ord.toType,
      ∃ (B : WeakCompactModel V κ) (_ : PosetIn B.carrier.toSet D.code) (_ : PosetIn (extension B.carrier.toSet D.code G) w),
        let W := extension (extension B.carrier.toSet D.code G) v r
        z ∈ B.carrier ∧ y ∈ extension B.carrier.toSet D.code G ∧ x ∈ W ∧ ZFCMinus W ∧ ClosedOmega W ∧
        (∃ S : ZFSet.{u}, S.toSet = W ∧ Nonempty (κ.ord.toType ≃ Shrink.{u} S.toSet)) ∧
        ∃ e : W ↪ₑ[setLanguage] {t | HasHereditarySizeLE κ t}, ∀ a, (e a).1 = a.1 := by
  intro D w G gen V₁ v r gr ambient x hx y hy z hz
  obtain ⟨_,rc,gf,eq,full⟩ := intrinsic_collapse_generic V₀ pw hn hlt R.mem c coeff subV G gen r gr ambient
  obtain ⟨B,p,q,h⟩ := collapse_model V₀ pw R hn hu hlt c hc G (Subtype.val '' r) gen rc gf full x hx y hy z hz
  refine ⟨B,p,q,?_⟩
  change _ ∧ _ ∧ x ∈ extension _ v r ∧ _
  rw [eq]
  exact h

end
end Threading.Material
