import StationaryPH.Levy.WeakCompact
import StationaryPH.Forcing.GroundWellFounded

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {ν κ Λ : Cardinal.{u}}

/-- The <κ-closed weak κ-model from the characterization after Definition 3.2(1).
The graph of its enumeration and the ultrafilter are in V. -/
structure WeakCompactModel (V : Set ZFSet.{u}) (κ : Cardinal.{u}) where
  carrier : ZFSet.{u}
  mem_ground : carrier ∈ V
  cardinality : ∃ f : κ.ord.toType ≃ Shrink.{u} carrier.toSet,
    graph (vertex κ) (groundElement carrier ∘ f) ∈ V
  model : ZFCMinus carrier.toSet
  kappa_mem : kappaSet κ ∈ carrier.toSet
  inclusion : carrier.toSet ↪ₑ[setLanguage] hereditarySets V κ.ord.toType
  inclusion_val : ∀ x, (inclusion x).1 = x.1
  closed : ClosedSequencesIn V carrier.toSet κ
  U : NormalMUltrafilter carrier.toSet (vertex κ)
  ultrafilter_mem : UltrafilterIn V U
  complete : ∀ δ : Ordinal.{u}, δ < κ.ord → ∀ A : δ.toType → Set κ.ord.toType,
    graph ordinalValue (fun i => subsetCode (vertex κ) (A i)) ∈ carrier.toSet →
    (∀ i, A i ∈ U.filter) → (⋂ i, A i) ∈ U.filter

/-- The ground-model weak compactness hypothesis in its closed-model form. -/
structure WeaklyCompactIn (V : Set ZFSet.{u}) (κ : Cardinal.{u}) : Prop where
  mem : ordinalSet κ ∈ V
  strongLimit : StrongLimitIn V κ
  models : ∀ x ∈ hereditarySets V κ.ord.toType, ∃ M : WeakCompactModel V κ, x ∈ M.carrier

/-- The stationary pattern when the extension contains the clubs of κ and the graph of the coloring. -/
theorem pattern_of_ground_sequences (v : ZFCMinus V) (pw : HasPowerSet V) (R : WeaklyCompactIn V κ)
    (hκ : κ.IsRegular) (hν : ν.IsRegular) (hL : ℵ₀ ≤ Λ) (hl : Λ < ν) (hlt : ν < κ)
    (seq : HasOrdinalSequences V ν κ) :
    let D := groundPoset ν κ hν.1
    ∀ (G : Set D.Condition), GenericOver V D.code G →
      (∀ C : Set κ.ord.toType, IsClub C → subsetCode (vertex κ) C ∈ extension V D.code G) →
      ∀ c : PairColoring κ.ord.toType Λ.ord.toType,
        Coding.coloringGraphWith (vertex κ) (vertex Λ) c ∈ extension V D.code G →
        ∃ (B : Set κ.ord.toType) (i : Λ.ord.toType), StationaryPattern c i B := by
  intro D G gen clubs c colorin
  have hp := hereditary_ground_of_sequences v pw hκ R.strongLimit R.mem hlt seq
  have hpV := hereditarySets_subset v hp
  have poset := D.posetIn v hpV
  have hκW := ground_subset_extension v (poset.conditions ⊤) (gen.top_mem poset) R.mem
  let e := Ordinal.principalSegToType (ord_lt_ord.2 (hl.trans hlt))
  have hc := hereditary_coloringWith (poset.extension_zfc v D.code_injective gen) hκ.1 hκW (vertex Λ)
    (fun i => ZFSet.mem_range.2 ⟨e i,ordinalValue_principal e i⟩) c colorin
  have hp' : Hereditary V (vertex κ) (ZFSet.range D.code) := D.range_code.symm ▸ hp
  have he := hereditaryExtension_eq hκ.1 D.code_injective v poset R.mem hp' gen
  obtain ⟨τ,hτ,val⟩ := (Set.ext_iff.1 he _).2 hc
  obtain ⟨M,hpair⟩ := R.models _ (hereditary_pair v hκ.1 R.mem hp hτ)
  have pm := M.model.transitive hpair (ZFSet.mem_pair.2 (Or.inl rfl))
  have hτm := M.model.transitive hpair (ZFSet.mem_pair.2 (Or.inr rfl))
  obtain ⟨index,hindex⟩ := M.cardinality
  have small := Order.succ_le_of_lt hl
  have cl : ClosedSequences M.carrier.toSet (Order.succ Λ) := fun δ hδ f hf =>
    M.closed δ (hδ.trans_le (ord_le_ord.2 (small.trans hlt.le))) f hf
      (enumerated_sequence_mem v hκ hlt hpV index hindex (hδ.trans_le (ord_le_ord.2 small)) f hf)
  have ω₁ : ℵ₁ ≤ κ := succ_aleph0 ▸ (Order.succ_le_of_lt (hL.trans_lt (hl.trans hlt)))
  have wf := GroundUltrapower.wellFounded M.model M.kappa_mem M.U v M.mem_ground M.ultrafilter_mem
    (hL.trans_lt (hl.trans hlt)) (fun δ hd => M.closed δ (hd.trans_le (ord_le_ord.2 ω₁))) M.complete
  let E := ofUltrapower M.model M.kappa_mem M.U wf hν.1 hlt pm
  have same : E.cut.P = D := by
    have ext {P Q : Poset.{u}} (e : P.carrier = Q.carrier) : P = Q := by
      cases P; cases Q; cases e; rfl
    exact ext E.lower_eq_ground
  have N := GroundUltrapower.target_subset M.model M.kappa_mem M.U v M.mem_ground M.ultrafilter_mem wf
  have H := stationaryPattern_of_ultrapower v M.model M.kappa_mem M.U wf N hκ hν hL hl hlt pm cl
    M.inclusion M.inclusion_val (fun θ _ hθ => (powerlt_le_powerlt_left hl.le).trans_lt
      (powerlt_of_ordinalSequences v R.strongLimit hκ.1 hlt R.mem seq hθ))
  change ∀ (G : Set E.cut.P.Condition), GenericOver V E.cut.P.code G →
    (∀ C : Set κ.ord.toType, IsClub C → subsetCode (vertex κ) C ∈ extension V E.cut.P.code G) →
    ∀ c : PairColoring κ.ord.toType Λ.ord.toType,
      Coding.coloringGraphWith (vertex κ) (vertex Λ) c ∈ extension M.carrier.toSet E.cut.P.code G →
      ∃ (B : Set κ.ord.toType) (i : Λ.ord.toType), StationaryPattern c i B at H
  rw [same] at H
  exact H G gen clubs c ⟨τ,hτm,val⟩

/-- Theorem 1.1 in a generic extension taken as the ambient universe. -/
theorem theorem_1_1_in_generic_extension (v : ZFCMinus V) (pw : HasPowerSet V) (R : WeaklyCompactIn V κ)
    (hν : ν.IsRegular) (hu : ℵ₀ < ν) (hlt : ν < κ) :
    let D := collapse v ν (aleph0_pos.trans_le hν.1) (ordinalSet ν) (ordinalSet κ)
    ∀ (G : Set D.Condition), GenericOver V D.code G → extension V D.code G = Set.univ →
      κ = Order.succ ν ∧ ∀ Λ : Cardinal.{u}, ℵ₀ ≤ Λ → Λ < ν →
        ∀ c : PairColoring κ.ord.toType Λ.ord.toType,
          ∃ (B : Set κ.ord.toType) (i : Λ.ord.toType), StationaryPattern c i B := by
  intro D G gen hW
  have seq := ordinalSequences_of_extension v pw hν hlt R.mem G gen (hW.symm ▸
    (show HasOrdinalSequences Set.univ ν κ from fun _ _ _ => trivial))
  have hn := v.transitive R.mem (mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal ν) ((size_ordinalSet ν).trans_lt hlt))
  have hP : D.carrier ∈ V := carrier_mem v pw hn hn R.mem
  have succ := successor_in_extension v hu.le hlt R.mem hP G gen
  have hsucc := eq_succ_of_collapsed ((D.posetIn v hP).extension_zfc v D.code_injective gen).transitive
    hlt succ.2.1.1 succ.2.2.2
  have hκ : κ.IsRegular := hsucc ▸ isRegular_succ hν.1
  refine ⟨hsucc,?_⟩
  intro Λ hL hl
  have same : groundPoset ν κ hν.1 = D := by
    change (Poset.mk _ _ : Poset) = Poset.mk _ _
    rw [Poset.mk.injEq]; exact ground_eq_internal v seq R.mem hlt
  have h := pattern_of_ground_sequences v pw R hκ hν hL hl hlt seq
  change ∀ G, GenericOver V (groundPoset ν κ hν.1).code G →
    (∀ C : Set κ.ord.toType, IsClub C → subsetCode (vertex κ) C ∈ extension V (groundPoset ν κ hν.1).code G) →
      ∀ c : PairColoring κ.ord.toType Λ.ord.toType,
      Coding.coloringGraphWith (vertex κ) (vertex Λ) c ∈ extension V (groundPoset ν κ hν.1).code G →
      ∃ (B : Set κ.ord.toType) (i : Λ.ord.toType), StationaryPattern c i B at h
  rw [same] at h
  exact fun c => h G gen (fun _ _ => hW.symm ▸ trivial) c (hW.symm ▸ trivial)

end
end Levy
