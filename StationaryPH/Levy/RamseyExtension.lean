import StationaryPH.Levy.Ramsey
import StationaryPH.Levy.Agreement
import StationaryPH.Forcing.InternalSequences
import StationaryPH.Forcing.GroundUltrapower

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {ν κ : Cardinal.{u}}

/-- Definition 3.2(2) in the ground model, with κ a cardinal of the ambient universe. -/
structure RamseyIn (V : Set ZFSet.{u}) (κ : Cardinal.{u}) : Prop where
  mem : ordinalSet κ ∈ V
  strongLimit : StrongLimitIn V κ
  models : ∀ x ∈ hereditarySets V κ.ord.toType, ∃ R : RamseyModel V κ, x ∈ R.carrier ∧ UltrafilterIn V R.U

theorem eq_succ_of_collapsed {W : Set ZFSet.{u}} (hw : Transitive W)
    (hlt : ν < κ) (hk : ordinalSet κ ∈ W)
    (hs : ∀ a ∈ ordinalSet κ, ordinalSet ν ∈ a → ¬ IsCardinalIn W a) :
    κ = Order.succ ν := by
  refine le_antisymm ?_ (Order.succ_le_of_lt hlt)
  by_contra! h
  let μ := Order.succ ν
  have hm : ordinalSet μ ∈ ordinalSet κ := mem_of_ordinal_of_size_lt
    (ordinalSet_isOrdinal μ) ((size_ordinalSet μ).trans_lt h)
  have hn : ordinalSet ν ∈ ordinalSet μ := mem_of_ordinal_of_size_lt
    (ordinalSet_isOrdinal ν) ((size_ordinalSet ν).trans_lt (Order.lt_succ ν))
  exact hs _ hm hn (ordinalSet_isCardinalIn W μ (hw hk hm))

/-- The conclusion of Theorem 1.2 for the collapse calculated in V,
when V contains the ordinal sequences of length less than ν into κ. -/
theorem ramsey_extension_of_sequences (v : ZFCMinus V) (pw : HasPowerSet V)
    (R : RamseyIn V κ) (hν : ν.IsRegular) (hu : ℵ₀ < ν) (hlt : ν < κ)
    (seq : HasOrdinalSequences V ν κ) :
    let D := collapse v ν (aleph0_pos.trans_le hν.1) (ordinalSet ν) (ordinalSet κ)
    ∀ (G : Set D.Condition), GenericOver V D.code G →
      let W := extension V D.code G
      κ = Order.succ ν ∧ ∀ c : PairColoring κ.ord.toType, Coding.coloringGraph (vertex κ) c ∈ W →
        ∃ (i : ℕ) (X : Set κ.ord.toType), subsetCode (vertex κ) X ∈ W ∧
          StationaryOver W X ∧ ∀ F : Finset κ.ord.toType, ↑F ⊆ X → StationaryOver W (gamma c i X F) := by
  intro D G gen W
  have hn := v.transitive R.mem (mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal ν) ((size_ordinalSet ν).trans_lt hlt))
  have hd : D.carrier ∈ V := carrier_mem v pw hn hn R.mem
  have succ := successor_in_extension v hν.1 hlt R.mem hd G gen
  have hsucc := eq_succ_of_collapsed ((D.posetIn v hd).extension_zfc v D.code_injective gen).transitive
    hlt succ.2.1.1 succ.2.2.2
  have hκ : κ.IsRegular := hsucc ▸ isRegular_succ hν.1
  have hP := hereditary_ground_of_sequences v pw hκ R.strongLimit R.mem hlt seq
  have equality : groundPoset ν κ hν.1 = D := by
    change (Poset.mk _ _ : Poset) = Poset.mk _ _
    rw [Poset.mk.injEq]
    exact ground_eq_internal v seq R.mem hlt
  have st := stationary_of_ramsey_models v hκ hν hu hlt R.mem hP (fun x hx => by
    obtain ⟨M,hm,_⟩ := R.models x hx; exact ⟨M,hm⟩)
  change ∀ (G : Set (groundPoset ν κ hν.1).Condition), GenericOver V (groundPoset ν κ hν.1).code G →
    ∀ c : PairColoring κ.ord.toType, Coding.coloringGraph (vertex κ) c ∈ extension V (groundPoset ν κ hν.1).code G →
      ∃ (i : ℕ) (X : Set κ.ord.toType), subsetCode (vertex κ) X ∈ extension V (groundPoset ν κ hν.1).code G ∧
        StationaryOver (extension V (groundPoset ν κ hν.1).code G) X ∧ ∀ F : Finset κ.ord.toType, ↑F ⊆ X →
          StationaryOver (extension V (groundPoset ν κ hν.1).code G) (gamma c i X F) at st
  rw [equality] at st
  exact ⟨hsucc,st G gen⟩

/-- The collapse in V adds no ordinal sequences of length less than ν into κ. -/
theorem ordinalSequences_of_extension (v : ZFCMinus V) (pw : HasPowerSet V)
    (hν : ν.IsRegular) (hlt : ν < κ) (hk : ordinalSet κ ∈ V) :
    let D := collapse v ν (aleph0_pos.trans_le hν.1) (ordinalSet ν) (ordinalSet κ)
    ∀ (G : Set D.Condition), GenericOver V D.code G →
      HasOrdinalSequences (extension V D.code G) ν κ → HasOrdinalSequences V ν κ := by
  intro D G gen h δ hd f
  have hn := v.transitive hk (mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal ν) ((size_ordinalSet ν).trans_lt hlt))
  have hP : D.carrier ∈ V := carrier_mem v pw hn hn hk
  exact (D.posetIn v hP).sequence_mem_of_internallyClosed v D.code_injective gen
    (internallyClosed v hν _ _) hn δ hd (vertex κ ∘ f) (ordinalSet κ) hk
    (fun i => ZFSet.mem_range.2 ⟨f i,rfl⟩) (h δ hd f)

/-- Theorem 1.2 in a generic extension taken as the ambient universe.
The strong limit and model selection hypotheses are in V. -/
theorem theorem_1_2_in_generic_extension (v : ZFCMinus V) (pw : HasPowerSet V)
    (R : RamseyIn V κ) (hν : ν.IsRegular) (hu : ℵ₀ < ν) (hlt : ν < κ) :
    let D := collapse v ν (aleph0_pos.trans_le hν.1) (ordinalSet ν) (ordinalSet κ)
    ∀ (G : Set D.Condition), GenericOver V D.code G → extension V D.code G = Set.univ →
      κ = Order.succ ν ∧ ∀ c : PairColoring κ.ord.toType, ∃ (i : ℕ) (X : Set κ.ord.toType),
        Stationary X ∧ ∀ F : Finset κ.ord.toType, ↑F ⊆ X → Stationary (gamma c i X F) := by
  intro D G gen hW
  have ground := ordinalSequences_of_extension v pw hν hlt R.mem G gen
    (hW.symm ▸ (show HasOrdinalSequences Set.univ ν κ from fun _ _ _ => trivial))
  obtain ⟨succ,st⟩ := ramsey_extension_of_sequences v pw R hν hu hlt ground G gen
  rw [hW] at st
  refine ⟨succ,fun c => ?_⟩
  obtain ⟨i,X,_,hx,hf⟩ := st c trivial
  exact ⟨i,X,fun C hC => hx C trivial hC,fun F hF C hC => hf F hF C trivial hC⟩

end
end Levy
