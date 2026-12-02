import StationaryPH.Iteration.NamedSecondLift

namespace Threading.Material
open Set Cardinal FirstOrder Extraction Extraction.InternalSets Forcing Forcing.SetFormula Levy
universe u
noncomputable section
variable {ν κ : Cardinal.{u}} {V : Set ZFSet.{u}} {A : Type u} [AddCommGroup A] [Countable A]

/-- Lemma 7.4. In the two-step extension, each x ∈ H(κ⁺) is in a countably closed weak κ-model W
≺ H(κ⁺). A countably closed forcing gives an elementary embedding of W with critical point κ. -/
theorem intrinsic_collapse_embedding (v : ZFCMinus V) (pw : HasPowerSet V) (R : WeaklyCompactIn V κ)
    (hn : ν.IsRegular) (hu : ℵ₀ < ν) (hlt : ν < κ) (c : A ↪ ZFSet.{u}) (hc : ∀ b, c b ∈ ordinalSet κ)
    (coeff : ZFSet.range c ∈ V) (subV : groupSub c ∈ V) :
    let D := Levy.collapse v ν (aleph0_pos.trans_le hn.1) (ordinalSet ν) (ordinalSet κ)
    ∀ G : Set D.Condition, GenericOver V D.code G →
      let V₁ := extension V D.code G
      let w := fun p : InternalApprox (κ := κ) V₁ c => p.1.code (entryCoding c)
      ∀ r : Set (InternalApprox (κ := κ) V₁ c), GenericOver V₁ w r → extension V₁ w r = Set.univ →
      ∀ x, HasHereditarySizeLE κ x →
      ∃ W : Set ZFSet.{u}, x ∈ W ∧ ZFCMinus W ∧ ClosedOmega W ∧
        (∃ t : ZFSet.{u}, t.toSet = W ∧ Nonempty (κ.ord.toType ≃ Shrink.{u} t.toSet)) ∧
        (∃ i : W ↪ₑ[setLanguage] {t | HasHereditarySizeLE κ t}, ∀ a, (i a).1 = a.1) ∧
        ∃ (Q : Type u) (_ : Preorder Q) (_ : OrderTop Q), ClosedBelow (ℵ₁ : Cardinal.{u}) (univ : Set Q) ∧
          Nonempty (ForcedEmbedding W κ Q ⊤) := by
  intro D G gen V₁ w r gr amb x hx
  obtain ⟨B,N,E,F,_,_,a⟩ := intrinsic_collapse_ultrapower v pw R hn hu hlt c hc coeff subV G gen r gr amb x hx
  exact ⟨_,a.parameter,a.model,a.closed,a.cardinality,a.elementary,
    a.named_second_lift v R.mem hn (succ_aleph0 ▸ Order.succ_le_of_lt hu) hc⟩

end
end Threading.Material
