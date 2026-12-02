import StationaryPH.Forcing.BooleanPrincipal
import StationaryPH.Forcing.StationaryReflection

namespace Forcing.BooleanLift
open Set Cardinal FirstOrder Extraction Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {κ : Cardinal.{u}} {M N : Set ZFSet.{u}} {P Q R : Type u}
    [PartialOrder P] [OrderTop P] [PartialOrder Q] [OrderTop Q] [PartialOrder R] [OrderTop R]
    (A : BooleanLift κ M N P Q R)

include A in
theorem kappaRangeM : ZFSet.range (vertex κ) ∈ M := (range_eq_subsetCode _).symm ▸ A.kappa_mem
include A in
theorem kappaRangeN : ZFSet.range (vertex κ) ∈ N := (range_eq_subsetCode _).symm ▸ A.kappaN

theorem same_subsets (hu : ℵ₀ ≤ κ) (hP : Hereditary M (vertex κ) (ZFSet.range A.w))
    (hs : SameSubsets (vertex κ) M N) : SameSubsets (vertex κ) A.W A.NG := by
  have herm := same_hereditary (v := vertex κ) A.ground.separationReplacement A.model.separationReplacement
    (A.ground.collapseClosed (vertex κ) ordinalValue_injective) (A.model.collapseClosed (vertex κ) ordinalValue_injective)
    ordinalValue_injective (OrdinalPairing.pairing hu).toEquiv (OrdinalPairing.graph_mem A.ground hu A.kappaRangeM)
    (OrdinalPairing.graph_mem A.model hu A.kappaRangeN) hs (ZFSet.range A.w)
  exact same_subsets_forcing hu A.ground A.model A.hw A.poset A.pP A.kappaRangeM A.kappaRangeN hP (herm.1 hP) hs A.groundGeneric A.generic

theorem properties (hu : ℵ₀ < κ) (hP : Hereditary M (vertex κ) (ZFSet.range A.w))
    (hs : SameSubsets (vertex κ) M N) : LocalIdealProperties (vertex κ) A.W A.ideal :=
  ⟨fun a ⟨x,h⟩ => A.bounded_null a x h,
    fun a h => A.club_compl_null a h (Ordinal.toType_nonempty_iff_ne_zero.2 (mt Cardinal.ord_eq_zero.1 (aleph0_pos.trans hu).ne')),
    A.countable_union_null hu,A.diagonal_null,A.null_indices (A.same_subsets hu.le hP hs)⟩

abbrev denseFamily := {a : A.algebra | a ∉ A.ideal ∧ A.seedValue a ∈ range (iota (P := Q))}

private theorem closedDense_of_range {μ : Cardinal.{u}} (hμ : μ ≤ κ) (hW : ClosedSequences A.W μ)
    (hsep : Separative Q) (hQ : ClosedBelow μ (univ : Set Q)) (hrep : ∀ q : Q, ∃ a, A.seedValue a = iota q) :
    (∀ a, a ∉ A.ideal → ∃ d ∈ A.denseFamily, d ≤ a) ∧ ClosedBelow μ A.denseFamily := by
  let E := range (iota (P := Q))
  have he : ClosedBelow μ E := by
    intro δ hδ hd f hanti hf
    choose q hq using hf
    have ha : Antitone q := fun a b hab => (iota_le_iota_iff hsep _ _).1 (by rw [hq,hq]; exact hanti hab)
    obtain ⟨q₀,_,hq₀⟩ := hQ δ hδ hd q ha (fun _ => trivial)
    exact ⟨iota q₀,⟨_,rfl⟩,fun i => hq i ▸ (iota_le_iota_iff hsep _ _).2 (hq₀ i)⟩
  apply closedDense_of_closedSequences A.modelW.separationReplacement.toSetOperations ordinalValue_injective A.kappaW
    hW A.ideal (A.completeOnSequences hμ) A.quotientEmbedding (map_bot A.seedHom) E
  · rintro _ ⟨q,rfl⟩; exact iota_ne_bot q
  · intro b hb; obtain ⟨q,hq⟩ := iota_dense b hb; exact ⟨iota q,⟨q,rfl⟩,hq⟩
  · exact he
  · rintro _ ⟨q,rfl⟩
    obtain ⟨a,ha⟩ := hrep q
    exact ⟨IdealQuotient.mk A.ideal a,ha⟩

theorem closure_of_closed {U : NormalMUltrafilter M (vertex κ)} (N₀ : TransitiveUltrapower U) (hN : N = SetFormula.target N₀)
    {μ : Cardinal.{u}} (hμ : μ ≤ κ) (hcl : ClosedSequences M μ) (hq : InternallyClosed N A.v μ) :
    ClosedSequences A.W μ ∧ ClosedBelow μ (univ : Set Q) := by
  have hclN : ClosedSequences N μ := by
    rw [hN]; exact closedSequences_ultrapower A.ground A.kappaRangeM N₀ (hN ▸ A.model.separationReplacement) hμ hcl
  exact ⟨closedSequences_extension A.ground (A.poset.conditions ⊤) (A.groundGeneric.top_mem A.poset) hcl,
    closedBelow_of_internal hclN A.pQ.conditions hq⟩

theorem closure {U : NormalMUltrafilter M (vertex κ)} (N₀ : TransitiveUltrapower U) (hN : N = SetFormula.target N₀)
    {V : Set ZFSet.{u}} {μ : Cardinal.{u}} (hμ : μ ≤ κ) (hm : ClosedSequencesIn V M μ)
    (hn : NoNewSequences V μ) (hmV : ∃ a ∈ V, ∀ x ∈ M, x ∈ a) (hq : InternallyClosed N A.v μ) :
    ClosedSequences A.W μ ∧ ClosedBelow μ (univ : Set Q) :=
  A.closure_of_closed N₀ hN hμ (closedSequences_of_noNew hm hn hmV) hq

/-- Lemma 5.4. Both closure assertions and the closed dense family, under inclusion. -/
theorem closedDense_of_closed {U : NormalMUltrafilter M (vertex κ)} (N₀ : TransitiveUltrapower U) (hN : N = SetFormula.target N₀)
    (hj : ∀ x : M, (A.j x).1 = N₀.j A.ground.separationReplacement A.kappaRangeM x.1 x.2)
    {μ : Cardinal.{u}} (hμ : μ ≤ κ) (hcl : ClosedSequences M μ) (hq : InternallyClosed N A.v μ) (hsep : Separative Q) :
    ClosedSequences A.W μ ∧ CompleteOn A.algebra A.ideal μ ∧
    (∀ a, a ∉ A.ideal → ∃ d ∈ A.denseFamily, d ≤ a) ∧ ClosedBelow μ A.denseFamily := by
  obtain ⟨hW,hQ⟩ := A.closure_of_closed N₀ hN hμ hcl hq
  exact ⟨hW,completeOn_of_closedSequences _ _ _ hW A.ideal (A.completeOnSequences hμ),
    A.closedDense_of_range hμ hW hsep hQ (A.principal N₀ hj)⟩

theorem closedDense {U : NormalMUltrafilter M (vertex κ)} (N₀ : TransitiveUltrapower U) (hN : N = SetFormula.target N₀)
    (hj : ∀ x : M, (A.j x).1 = N₀.j A.ground.separationReplacement A.kappaRangeM x.1 x.2)
    {V : Set ZFSet.{u}} {μ : Cardinal.{u}} (hμ : μ ≤ κ) (hm : ClosedSequencesIn V M μ)
    (hn : NoNewSequences V μ) (hmV : ∃ a ∈ V, ∀ x ∈ M, x ∈ a) (hq : InternallyClosed N A.v μ) (hsep : Separative Q) :
    ClosedSequences A.W μ ∧ CompleteOn A.algebra A.ideal μ ∧
    (∀ a, a ∉ A.ideal → ∃ d ∈ A.denseFamily, d ≤ a) ∧ ClosedBelow μ A.denseFamily :=
  A.closedDense_of_closed N₀ hN hj hμ (closedSequences_of_noNew hm hn hmV) hq hsep

private theorem countablyClosed {B : Type*} [Preorder B] {D : Set B} {μ : Cardinal.{u}} (hμ : ℵ₀ < μ) (h : ClosedBelow μ D)
    (f : ℕ → B) (hf : ∀ n, f n ∈ D) (ha : ∀ n, f (n+1) ≤ f n) : ∃ d ∈ D, ∀ n, d ≤ f n := by
  letI : WellFoundedLT (ULift.{u} ℕ) := ⟨InvImage.wf ULift.down Nat.lt_wfRel.wf⟩
  let δ := Ordinal.type ((· < ·) : ULift.{u} ℕ → _ → Prop)
  let e : δ.toType ≃o ULift.{u} ℕ := OrderIso.ofRelIsoLT (Classical.choice (Ordinal.type_eq.mp (Ordinal.type_toType δ)))
  have hpos : 0 < δ := lt_of_le_of_ne bot_le (Ordinal.type_ne_zero_iff_nonempty.2 inferInstance).symm
  have hδ : δ < μ.ord := Cardinal.lt_ord.2 (by simpa [δ,Ordinal.card_type] using hμ)
  obtain ⟨x,hx,hle⟩ := h δ hpos hδ (fun i => f (e i).down)
    (fun _ _ hh => antitone_nat_of_succ_le ha (e.monotone hh)) (fun _ => hf _)
  exact ⟨x,hx,fun n => by simpa using hle (e.symm (ULift.up n))⟩

/-- Lemma 5.5 for the ideal from the Boolean values of the product factorization. -/
theorem extraction_of_closed {U : NormalMUltrafilter M (vertex κ)} (N₀ : TransitiveUltrapower U) (hN : N = SetFormula.target N₀)
    (hU : U.WeaklyAmenable) (hj : ∀ x : M, (A.j x).1 = N₀.j A.ground.separationReplacement A.kappaRangeM x.1 x.2)
    (hP : Hereditary M (vertex κ) (ZFSet.range A.w)) {μ : Cardinal.{u}}
    (hreg : κ.IsRegular) (hu : ℵ₀ < μ) (hμ : μ ≤ κ) (hcl : ClosedSequences M μ) (hq : InternallyClosed N A.v μ) (hsep : Separative Q)
    (c : PairColoring κ.ord.toType) (hc : Coding.coloringGraph (vertex κ) c ∈ A.W) :
    ∃ (i : ℕ) (X : A.algebra), X ∉ A.ideal ∧ ∀ F : Finset κ.ord.toType, ↑F ⊆ X.1 →
      ∃ Y : A.algebra, Y.1 = gamma c i X.1 F ∧ Y ∉ A.ideal := by
  obtain ⟨cl,_,hd,hcl⟩ := A.closedDense_of_closed N₀ hN hj hμ hcl hq hsep
  have hs : SameSubsets (vertex κ) M N := by
    rw [hN]
    exact sameSubsets_of_weaklyAmenable A.ground.separationReplacement A.kappaRangeM N₀ hU
  apply local_extraction hreg (hu.trans_le hμ) A.modelW A.kappaW (closedOmega_of_closedSequences hu cl) A.ideal
    (A.properties (hu.trans_le hμ) hP hs) _ c hc
  exact ⟨A.denseFamily,fun _ h => h.1,hd,countablyClosed hu hcl⟩

theorem extraction {U : NormalMUltrafilter M (vertex κ)} (N₀ : TransitiveUltrapower U) (hN : N = SetFormula.target N₀)
    (hU : U.WeaklyAmenable) (hj : ∀ x : M, (A.j x).1 = N₀.j A.ground.separationReplacement A.kappaRangeM x.1 x.2)
    (hP : Hereditary M (vertex κ) (ZFSet.range A.w)) {V : Set ZFSet.{u}} {μ : Cardinal.{u}}
    (hreg : κ.IsRegular) (hu : ℵ₀ < μ) (hμ : μ ≤ κ) (hm : ClosedSequencesIn V M μ)
    (hn : NoNewSequences V μ) (hmV : ∃ a ∈ V, ∀ x ∈ M, x ∈ a) (hq : InternallyClosed N A.v μ) (hsep : Separative Q)
    (c : PairColoring κ.ord.toType) (hc : Coding.coloringGraph (vertex κ) c ∈ A.W) :
    ∃ (i : ℕ) (X : A.algebra), X ∉ A.ideal ∧ ∀ F : Finset κ.ord.toType, ↑F ⊆ X.1 →
      ∃ Y : A.algebra, Y.1 = gamma c i X.1 F ∧ Y ∉ A.ideal :=
  A.extraction_of_closed N₀ hN hU hj hP hreg hu hμ (closedSequences_of_noNew hm hn hmV) hq hsep c hc

theorem positive_stationaryOver (hne : Nonempty κ.ord.toType) (a : A.algebra) (ha : a ∉ A.ideal) :
    StationaryOver A.W a.1 := by
  intro C hc hclub
  let b : A.algebra := ⟨C,hc⟩
  by_contra h
  exact ha (A.ideal.lower (show a ≤ bᶜ from fun x hx hC => h ⟨x,hx,hC⟩) (A.club_compl_null b hclub hne))

/-- The stationary extraction in V[G] for a coloring in M[G]. -/
theorem stationary_extraction_of_closed {U : NormalMUltrafilter M (vertex κ)} (N₀ : TransitiveUltrapower U)
    (hN : N = SetFormula.target N₀) (hU : U.WeaklyAmenable)
    (hj : ∀ x : M, (A.j x).1 = N₀.j A.ground.separationReplacement A.kappaRangeM x.1 x.2)
    (hP : Hereditary M (vertex κ) (ZFSet.range A.w)) {V : Set ZFSet.{u}} {μ : Cardinal.{u}}
    (hreg : κ.IsRegular) (hu : ℵ₀ < μ) (hμ : μ ≤ κ) (hcl : ClosedSequences M μ) (hq : InternallyClosed N A.v μ) (hsep : Separative Q)
    (V₀ : ZFCMinus V) (pV : PosetIn V A.w) (gV : GenericOver V A.w A.G)
    (hk : ZFSet.range (vertex κ) ∈ V) (hPV : Hereditary V (vertex κ) (ZFSet.range A.w))
    (j : M ↪ₑ[setLanguage] {x | Hereditary V (vertex κ) x}) (incl : ∀ a, (j a).1 = a.1)
    (c : PairColoring κ.ord.toType) (hc : Coding.coloringGraph (vertex κ) c ∈ A.W) :
    ∃ (i : ℕ) (X : Set κ.ord.toType), subsetCode (vertex κ) X ∈ extension V A.w A.G ∧
      StationaryOver (extension V A.w A.G) X ∧ ∀ F : Finset κ.ord.toType, ↑F ⊆ X →
      StationaryOver (extension V A.w A.G) (gamma c i X F) := by
  have hMV : M ⊆ V := by
    intro x hx
    have h := (j ⟨x,hx⟩).2
    rw [show (j ⟨x,hx⟩).1 = x from incl _] at h
    obtain ⟨t,ht,_,hz,_⟩ := (hereditary_iff V₀.separationReplacement.toSetOperations).1 h
    exact V₀.transitive ht hz
  have hne := Ordinal.toType_nonempty_iff_ne_zero.2 (mt Cardinal.ord_eq_zero.1 (aleph0_pos.trans_le (hu.le.trans hμ)).ne')
  have stat (a : A.algebra) (ha : a ∉ A.ideal) := stationary_extension_of_elementary A.hw A.ground A.poset
    A.groundGeneric V₀ pV gV (hu.le.trans hμ) hk hPV j incl A.kappaW a.2 (A.positive_stationaryOver hne a ha)
  obtain ⟨i,X,hX,H⟩ := A.extraction_of_closed N₀ hN hU hj hP hreg hu hμ hcl hq hsep c hc
  obtain ⟨τ,hτ,hval⟩ := X.2
  refine ⟨i,X.1,⟨τ,hMV hτ,hval⟩,stat X hX,?_⟩
  intro F hF
  obtain ⟨Y,he,hY⟩ := H F hF
  exact he ▸ stat Y hY

theorem stationary_extraction {U : NormalMUltrafilter M (vertex κ)} (N₀ : TransitiveUltrapower U)
    (hN : N = SetFormula.target N₀) (hU : U.WeaklyAmenable)
    (hj : ∀ x : M, (A.j x).1 = N₀.j A.ground.separationReplacement A.kappaRangeM x.1 x.2)
    (hP : Hereditary M (vertex κ) (ZFSet.range A.w)) {V : Set ZFSet.{u}} {μ : Cardinal.{u}}
    (hreg : κ.IsRegular) (hu : ℵ₀ < μ) (hμ : μ ≤ κ) (hm : ClosedSequencesIn V M μ)
    (hn : NoNewSequences V μ) (hmV : ∃ a ∈ V, ∀ x ∈ M, x ∈ a) (hq : InternallyClosed N A.v μ) (hsep : Separative Q)
    (V₀ : ZFCMinus V) (pV : PosetIn V A.w) (gV : GenericOver V A.w A.G)
    (hk : ZFSet.range (vertex κ) ∈ V) (hPV : Hereditary V (vertex κ) (ZFSet.range A.w))
    (j : M ↪ₑ[setLanguage] {x | Hereditary V (vertex κ) x}) (incl : ∀ a, (j a).1 = a.1)
    (c : PairColoring κ.ord.toType) (hc : Coding.coloringGraph (vertex κ) c ∈ A.W) :
    ∃ (i : ℕ) (X : Set κ.ord.toType), subsetCode (vertex κ) X ∈ extension V A.w A.G ∧
      StationaryOver (extension V A.w A.G) X ∧ ∀ F : Finset κ.ord.toType, ↑F ⊆ X →
      StationaryOver (extension V A.w A.G) (gamma c i X F) :=
  A.stationary_extraction_of_closed N₀ hN hU hj hP hreg hu hμ (closedSequences_of_noNew hm hn hmV) hq hsep V₀ pV gV hk hPV j incl c hc

end
end Forcing.BooleanLift
