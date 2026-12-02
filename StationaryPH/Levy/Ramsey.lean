import StationaryPH.Levy.Stationary
import StationaryPH.Levy.ShortSequences

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction Extraction.InternalSets
universe u
noncomputable section
variable {κ ν : Cardinal.{u}} {V : Set ZFSet.{u}}
local notation "Hκ" => hereditarySets V κ.ord.toType

/-- The graph of a coloring in V with values below κ is in H(κ⁺) of V. -/
theorem hereditary_coloringWith (v : ZFCMinus V) (hu : ℵ₀ ≤ κ) (hd : ordinalSet κ ∈ V)
    {L : Type*} (w : L → ZFSet.{u}) (hw : ∀ i, w i ∈ ordinalSet κ)
    (c : PairColoring κ.ord.toType L) (hc : Coding.coloringGraphWith (vertex κ) w c ∈ V) :
    Coding.coloringGraphWith (vertex κ) w c ∈ Hκ := by
  classical
  let d := Enumeration.identity v hd
  let e := d.prod v ordinalValue_injective (OrdinalPairing.pairing hu).toEquiv (OrdinalPairing.graph_mem v hu hd) d
  let pairs (p : κ.ord.toType × κ.ord.toType) : ZFSet.{u} := {vertex κ p.1, vertex κ p.2}
  have t : Term V (prodCode (vertex κ) (vertex κ)) pairs := by
    simpa only [pairs,prodCode,firstCoord_pair,secondCoord_pair] using
      (Term.upair (Term.first (Term.input (W := V) (v := prodCode (vertex κ) (vertex κ)))) (Term.second .input))
  have hk := hereditary_carrier v hu hd
  have h (i : κ.ord.toType) := hereditarySets_transitive hk (ZFSet.mem_range.2 ⟨i,rfl⟩)
  have hp := (e.map v t).hereditary_range v hu hd (fun p => hereditary_pair v hu hd (h p.1) (h p.2))
  apply hereditary_of_subset v (hereditary_product v hu hd hp hk) hc
  intro z hz
  obtain ⟨a,rfl⟩ := ZFSet.mem_range.1 hz
  apply ZFSet.pair_mem_prod.2
  rcases Finset.card_eq_two.mp (pairEquivFinset _ a).2 with ⟨i,j,_,he⟩
  refine ⟨ZFSet.mem_range.2 ⟨(i,j),?_⟩,?_⟩
  · change pairs (i,j) = finCode (vertex κ) (pairEquivFinset _ a).1
    rw [he,Coding.finCode_pair]
  · exact hw (c a)

theorem hereditary_coloring (v : ZFCMinus V) (hu : ℵ₀ ≤ κ) (hd : ordinalSet κ ∈ V)
    (c : PairColoring κ.ord.toType) (hc : Coding.coloringGraph (vertex κ) c ∈ V) :
    Coding.coloringGraph (vertex κ) c ∈ Hκ := by
  apply hereditary_coloringWith v hu hd natCode _ c hc
  intro i
  apply omega_subset_carrier hu
  induction i with
  | zero => exact ZFSet.omega_zero
  | succ n ih => exact ZFSet.omega_succ ih

/-- The weakly amenable model in Definition 3.2(2), with countable closure in V.
The material bijection gives the cardinality of the model in V. -/
structure RamseyModel (V : Set ZFSet.{u}) (κ : Cardinal.{u}) where
  carrier : ZFSet.{u}
  mem_ground : carrier ∈ V
  cardinality : ∃ f : κ.ord.toType ≃ Shrink.{u} carrier.toSet,
    graph (vertex κ) (groundElement carrier ∘ f) ∈ V
  model : ZFCMinus carrier.toSet
  kappa_mem : kappaSet κ ∈ carrier.toSet
  inclusion : carrier.toSet ↪ₑ[setLanguage] hereditarySets V κ.ord.toType
  inclusion_val : ∀ x, (inclusion x).1 = x.1
  countably_closed : ClosedSequencesIn V carrier.toSet ℵ₁
  U : NormalMUltrafilter carrier.toSet (vertex κ)
  amenable : U.WeaklyAmenable
  complete : ∀ δ : Ordinal.{u}, δ < κ.ord → ∀ A : δ.toType → Set κ.ord.toType,
    graph ordinalValue (fun i => subsetCode (vertex κ) (A i)) ∈ carrier.toSet →
    (∀ i, A i ∈ U.filter) → (⋂ i, A i) ∈ U.filter

theorem wellFounded_of_closed {M : Set ZFSet.{u}} (m : ZFCMinus M) (hkM : kappaSet κ ∈ M)
    (U : NormalMUltrafilter M (vertex κ)) (hu : ℵ₀ < κ) (cl : ClosedSequences M ℵ₁)
    (comp : ∀ δ : Ordinal.{u}, δ < κ.ord → ∀ A : δ.toType → Set κ.ord.toType,
      graph ordinalValue (fun i => subsetCode (vertex κ) (A i)) ∈ M →
      (∀ i, A i ∈ U.filter) → (⋂ i, A i) ∈ U.filter) : WellFounded U.rel := by
  have hk : ordinalSet κ ∈ M := by
    change ZFSet.range (vertex κ) ∈ M
    rw [range_eq_subsetCode]; exact hkM
  apply U.wellFounded m.separationReplacement hk ordinalValue_injective
  intro A hA hf
  letI : WellFoundedLT (ULift.{u} ℕ) := ⟨InvImage.wf ULift.down Nat.lt_wfRel.wf⟩
  let δ := Ordinal.type ((· < ·) : ULift.{u} ℕ → _ → Prop)
  let e : δ.toType ≃o ULift.{u} ℕ := OrderIso.ofRelIsoLT (Classical.choice (Ordinal.type_eq.mp (Ordinal.type_toType δ)))
  have hδ {μ : Cardinal.{u}} (hμ : ℵ₀ < μ) : δ < μ.ord := lt_ord.2 (by simpa [δ,Ordinal.card_type] using hμ)
  let F (i : δ.toType) := A (e i).down
  have hg := cl δ (hδ aleph0_lt_aleph_one) (fun i => subsetCode (vertex κ) (F i)) (fun i => hA _)
  have z := comp δ (hδ hu) F hg (fun i => hf _)
  letI := U.proper
  obtain ⟨x,hx⟩ := Filter.nonempty_of_mem z
  exact ⟨x,mem_iInter.2 (fun n => by simpa only [F,e.apply_symm_apply] using mem_iInter.1 hx (e.symm (ULift.up n)))⟩

theorem RamseyModel.wellFounded_of_closed (R : RamseyModel V κ) (hu : ℵ₀ < κ) (cl : ClosedSequences R.carrier.toSet ℵ₁) :
    WellFounded R.U.rel :=
  Levy.wellFounded_of_closed R.model R.kappa_mem R.U hu cl R.complete

theorem RamseyModel.wellFounded (R : RamseyModel V κ) (hu : ℵ₀ < κ) (hn : NoNewSequences V ℵ₁) :
    WellFounded R.U.rel :=
  R.wellFounded_of_closed hu (closedSequences_of_noNew R.countably_closed hn ⟨R.carrier,R.mem_ground,fun _ hx => hx⟩)

/-- The stationary conclusion for every coloring in V[G], from the model selection
in Definition 3.2(2) and the hereditary-size bound for the ground collapse. -/
theorem stationary_of_ramsey_models (v : ZFCMinus V) (hreg : κ.IsRegular) (hν : ν.IsRegular)
    (hu : ℵ₀ < ν) (hlt : ν < κ) (hd : ordinalSet κ ∈ V)
    (hP : Embedding.ground (ν := ν) (κ := κ) ∈ Hκ)
    (models : ∀ x ∈ Hκ, ∃ R : RamseyModel V κ, x ∈ R.carrier)
    : let D := groundPoset ν κ hν.1
    ∀ (G : Set D.Condition), GenericOver V D.code G →
    ∀ c : PairColoring κ.ord.toType, Coding.coloringGraph (vertex κ) c ∈ extension V D.code G →
      ∃ (i : ℕ) (X : Set κ.ord.toType), subsetCode (vertex κ) X ∈ extension V D.code G ∧
        StationaryOver (extension V D.code G) X ∧ ∀ F : Finset κ.ord.toType, ↑F ⊆ X →
          StationaryOver (extension V D.code G) (gamma c i X F) := by
  intro D G gen c hc
  have huκ := hu.trans hlt
  have pV := D.posetIn v (hereditarySets_subset v hP)
  have hg := hereditary_coloring (pV.extension_zfc v D.code_injective gen) huκ.le
    (ground_subset_extension v (pV.conditions ⊤) (SetFormula.GenericOver.top_mem gen pV) hd) c hc
  have hPV : Hereditary V (vertex κ) (ZFSet.range D.code) := D.range_code.symm ▸ hP
  have he := hereditaryExtension_eq huκ.le D.code_injective v pV hd hPV gen
  obtain ⟨τ,hτ,eq⟩ := (Set.ext_iff.1 he _).2 hg
  obtain ⟨R,hpair⟩ := models _ (hereditary_pair v huκ.le hd hP hτ)
  have hPm := R.model.transitive hpair (ZFSet.mem_pair.2 (Or.inl rfl))
  have hτm := R.model.transitive hpair (ZFSet.mem_pair.2 (Or.inr rfl))
  have h1 : ℵ₁ ≤ ν := succ_aleph0 ▸ Order.succ_le_of_lt hu
  obtain ⟨e,he⟩ := R.cardinality
  have cl : ClosedSequences R.carrier.toSet ℵ₁ := fun δ hδ f hf =>
    R.countably_closed δ hδ f hf (enumerated_sequence_mem v hreg hlt (hereditarySets_subset v hP) e he
      (hδ.trans_le (ord_le_ord.2 h1)) f hf)
  have wf := R.wellFounded_of_closed huκ cl
  let E := ofUltrapower R.model R.kappa_mem R.U wf hν.1 hlt hPm
  have same : E.cut.P = D := by
    have ext {P Q : Poset.{u}} (e : P.carrier = Q.carrier) : P = Q := by
      cases P; cases Q; cases e; rfl
    exact ext E.lower_eq_ground
  have H := stationary_of_closed_ultrapower v R.model R.kappa_mem R.U R.amenable wf hreg hν hu hlt hPm
    R.inclusion R.inclusion_val cl
  change ∀ (G : Set E.cut.P.Condition), GenericOver V E.cut.P.code G →
    ∀ c : PairColoring κ.ord.toType, Coding.coloringGraph (vertex κ) c ∈ extension R.carrier.toSet E.cut.P.code G →
      ∃ (i : ℕ) (X : Set κ.ord.toType), subsetCode (vertex κ) X ∈ extension V E.cut.P.code G ∧
        StationaryOver (extension V E.cut.P.code G) X ∧ ∀ F : Finset κ.ord.toType, ↑F ⊆ X →
        StationaryOver (extension V E.cut.P.code G) (gamma c i X F) at H
  rw [same] at H
  exact H G gen c ⟨τ,hτm,eq⟩

end
end Levy
