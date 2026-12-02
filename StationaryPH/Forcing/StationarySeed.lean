import StationaryPH.Forcing.SequenceClosure
import StationaryPH.Forcing.ExtensionChoice
import StationaryPH.Forcing.LocalExtraction
import StationaryPH.Forcing.ProductGeneric
import StationaryPH.Forcing.SeedIndices
import StationaryPH.Forcing.HereditaryExtension

namespace Forcing
open Set Cardinal FirstOrder Extraction Extraction.InternalSets SetFormula
universe u v
noncomputable section

/-- A ground embedding j, a factorization j(P) ≃ P × Q in N, and generic filters for P and Q. -/
structure ProductFactorization (κ : Cardinal.{u}) (M N : Set ZFSet.{u}) (L : Type v) (P Q R : Type u)
    [PartialOrder P] [OrderTop P] [PartialOrder Q] [OrderTop Q] [PartialOrder R] [OrderTop R] where
  model : ZFCMinus M
  target : ZFCMinus N
  j : M ↪ₑ[setLanguage] N
  w : P → ZFSet.{u}
  v : Q → ZFSet.{u}
  r : R → ZFSet.{u}
  hw : Function.Injective w
  hv : Function.Injective v
  hr : Function.Injective r
  poset : PosetIn M w
  targetP : PosetIn N w
  tailPoset : PosetIn N v
  π : R ≃o P × Q
  graph_mem : graph r (prodCode w v ∘ π) ∈ N
  imagePoset : (j ⟨ZFSet.range w,poset.carrier⟩).1 = ZFSet.range r
  imageOrder : (j ⟨orderCode w,poset.order⟩).1 = orderCode r
  imageCond : ∀ p, (j ⟨w p,poset.conditions p⟩).1 = r (π.symm (p,⊤))
  kappa_mem : kappaSet κ ∈ M
  fixed : ∀ (a : κ.ord.toType) (ha : vertex κ a ∈ M), (j ⟨_,ha⟩).1 = vertex κ a
  moved : kappaSet κ ∈ (j ⟨_,kappa_mem⟩).1
  G : Set P
  groundGeneric : GenericOver M w G
  targetGeneric : GenericOver N w G
  tail : FilterFamily L Q
  tailGeneric : ∀ l, GenericOver (extension N w G) v (tail.filter l)

namespace ProductFactorization
variable {κ : Cardinal.{u}} {M N : Set ZFSet.{u}} {L : Type v} {P Q R : Type u}
    [PartialOrder P] [OrderTop P] [PartialOrder Q] [OrderTop Q] [PartialOrder R] [OrderTop R]
    (A : ProductFactorization κ M N L P Q R)

private theorem jr : PosetIn N A.r := by
  have hc := A.imagePoset ▸ (A.j ⟨ZFSet.range A.w,A.poset.carrier⟩).2
  exact ⟨fun p => A.target.transitive hc (ZFSet.mem_range.2 ⟨p,rfl⟩),hc,
    A.imageOrder ▸ (A.j ⟨orderCode A.w,A.poset.order⟩).2⟩

theorem modelW : ZFCMinus (extension M A.w A.G) :=
  A.poset.extension_zfc A.model A.hw A.groundGeneric

theorem modelNG : ZFCMinus (extension N A.w A.G) :=
  A.targetP.extension_zfc A.target A.hw A.targetGeneric

theorem productGeneric (l : L) : GenericOver N A.r {s | (A.π s).1 ∈ A.G ∧ (A.π s).2 ∈ A.tail.filter l} :=
  A.targetGeneric.product A.target A.targetP A.tailPoset A.hw A.hv A.hr A.π A.graph_mem
    (A.tailGeneric l) A.modelNG.separationReplacement

private theorem tail_top (l : L) : ⊤ ∈ A.tail.filter l := by
  obtain ⟨q,hq⟩ := A.tail.nonempty l
  exact A.tail.up l le_top hq

private theorem tailNG : PosetIn (extension N A.w A.G) A.v := by
  have h := ground_subset_extension A.target (A.targetP.conditions ⊤) (A.targetGeneric.top_mem A.targetP)
  exact ⟨fun q => h (A.tailPoset.conditions q),h A.tailPoset.carrier,h A.tailPoset.order⟩

/-- The elementary lifts j* to G × H obtained from the forcing theorem. -/
def productLift : ProductLift κ M N L P Q R where
  ground := A.model
  target := A.target
  j := A.j
  w := A.w
  r := A.r
  poset := A.poset
  imagePoset := A.imagePoset
  imageTop := (A.imageCond ⊤).trans (congrArg A.r (map_top A.π.symm))
  π := A.π
  G := A.G
  topG := A.groundGeneric.top_mem A.poset
  tail := A.tail
  topProduct := fun l => by simpa only [map_top] using And.intro (A.groundGeneric.top_mem A.poset) (A.tail_top l)
  lifted := fun l => GenericLift.ofGenerics A.poset A.jr A.j A.model A.target A.imagePoset _
    A.imageCond A.imageOrder A.hw A.hr A.groundGeneric
    (A.productGeneric l)
    (fun p hp => by simpa only [Set.mem_setOf_eq,A.π.apply_symm_apply] using And.intro hp (A.tail_top l))
  sourceOps := A.modelW.separationReplacement
  targetOps := fun l => (A.jr.extension_zfc A.target A.hr (A.productGeneric l)).separationReplacement
  kappa_mem := A.kappa_mem
  fixed := A.fixed
  moved := A.moved

def tailSystem : A.productLift.Tail A.v :=
  ⟨A.modelNG,A.tailNG,A.targetP.conditions ⊤,A.hr,A.graph_mem,
    fun l => A.tailNG.formulaGeneric A.hv A.modelNG (A.tailGeneric l)⟩

abbrev seed := A.tailSystem.seed

include A in
private theorem kappaM : ZFSet.range (vertex κ) ∈ M := by
  rw [range_eq_subsetCode]; exact A.kappa_mem

include A in
private theorem kappaN : ZFSet.range (vertex κ) ∈ N := by
  rw [range_eq_subsetCode]; exact A.target.transitive (A.j ⟨kappaSet κ,A.kappa_mem⟩).2 A.moved

private theorem hereditaryP (hu : ℵ₀ ≤ κ) (hP : Hereditary M (vertex κ) (ZFSet.range A.w))
    (hs : SameSubsets (vertex κ) M N) : Hereditary N (vertex κ) (ZFSet.range A.w) :=
  (same_hereditary (v := vertex κ) A.model.separationReplacement A.target.separationReplacement
    (A.model.collapseClosed (vertex κ) ordinalValue_injective) (A.target.collapseClosed (vertex κ) ordinalValue_injective)
    ordinalValue_injective (OrdinalPairing.pairing hu).toEquiv
    (OrdinalPairing.graph_mem A.model hu A.kappaM) (OrdinalPairing.graph_mem A.target hu A.kappaN)
    hs (ZFSet.range A.w)).1 hP

theorem same_subsets (hu : ℵ₀ ≤ κ) (hP : Hereditary M (vertex κ) (ZFSet.range A.w))
    (hs : SameSubsets (vertex κ) M N) :
    SameSubsets (vertex κ) (extension M A.w A.G) (extension N A.w A.G) :=
  same_subsets_forcing hu A.model A.target A.hw A.poset A.targetP A.kappaM A.kappaN
    hP (A.hereditaryP hu hP hs) hs A.groundGeneric A.targetGeneric

/-- Lemma 5.3(2) from preservation of the ground subsets of κ and Lemma 5.2. -/
theorem null_indices (hu : ℵ₀ ≤ κ) (hP : Hereditary M (vertex κ) (ZFSet.range A.w))
    (hs : SameSubsets (vertex κ) M N)
    (f : κ.ord.toType → A.productLift.algebra)
    (hf : graph (vertex κ) (fun x => subsetCode (vertex κ) (f x).1) ∈ extension M A.w A.G) :
    subsetCode (vertex κ) {x | f x ∈ A.seed.ideal} ∈ extension M A.w A.G := by
  have hdef := A.tailNG.definesForcing A.hv A.modelNG (memEval (0 : Fin 3) 1 2)
  exact ProductLift.Tail.null_indices (D := A.productLift) (v := A.v) A.tailSystem
    (A.same_subsets hu hP hs) ⟨forcingDefinition _,hdef⟩ f hf

/-- Lemma 5.3(3). Every condition of Q is represented in the quotient by the seed ideal. -/
theorem principal {U : NormalMUltrafilter M (vertex κ)} (N₀ : TransitiveUltrapower U)
    (hj : ∀ (a : M), (A.j a).1 = N₀.j A.model.separationReplacement
      (show ZFSet.range (vertex κ) ∈ M from (range_eq_subsetCode _).symm ▸ A.kappa_mem) a.1 a.2)
    (hsep : Separative Q) : ∀ q : Q, ∃ a, A.seed.seedValue a = iota q :=
  A.productLift.principal _ _ _ _ _ N₀ hj A.hw A.hr hsep

/-- Lemmas 5.3–5.5 for the seed ideal obtained from the product factorization of the normal ultrapower. -/
theorem extraction {U : NormalMUltrafilter M (vertex κ)} (N₀ : TransitiveUltrapower U)
    (hj : ∀ (a : M), (A.j a).1 = N₀.j A.model.separationReplacement
      (show ZFSet.range (vertex κ) ∈ M from (range_eq_subsetCode _).symm ▸ A.kappa_mem) a.1 a.2)
    (hP : Hereditary M (vertex κ) (ZFSet.range A.w)) (hs : SameSubsets (vertex κ) M N)
    {μ : Cardinal.{u}} (hreg : κ.IsRegular) (hμ : ℵ₀ < μ) (hκ : μ ≤ κ)
    (hW : ClosedSequences (extension M A.w A.G) μ) (hsep : Separative Q) (hQ : ClosedBelow μ (univ : Set Q))
    (c : PairColoring κ.ord.toType)
    (hc : Coding.coloringGraph (vertex κ) c ∈ extension M A.w A.G) :
    ∃ (i : ℕ) (X : A.productLift.algebra), X ∉ A.seed.ideal ∧
      ∀ F : Finset κ.ord.toType, ↑F ⊆ X.1 →
        ∃ Y : A.productLift.algebra, Y.1 = gamma c i X.1 F ∧ Y ∉ A.seed.ideal := by
  have hD : ZFSet.range (vertex κ) ∈ extension M A.w A.G := by rw [range_eq_subsetCode]; exact A.seed.carrier_mem
  let B := FiniteCodes.coding A.modelW (closedOmega_of_closedSequences hμ hW) (hμ.le.trans hκ) hD
  exact A.seed.extraction hreg hμ hκ hW hsep hQ (A.principal N₀ hj hsep) (A.null_indices (hμ.le.trans hκ) hP hs) B c hc

/-- Lemmas 5.3–5.5 for a weakly amenable M-ultrafilter. -/
theorem extraction_of_weaklyAmenable {U : NormalMUltrafilter M (vertex κ)} (N₀ : TransitiveUltrapower U)
    (hN : N = SetFormula.target N₀) (hU : U.WeaklyAmenable)
    (hj : ∀ (a : M), (A.j a).1 = N₀.j A.model.separationReplacement
      (show ZFSet.range (vertex κ) ∈ M from (range_eq_subsetCode _).symm ▸ A.kappa_mem) a.1 a.2)
    (hP : Hereditary M (vertex κ) (ZFSet.range A.w))
    {μ : Cardinal.{u}} (hreg : κ.IsRegular) (hμ : ℵ₀ < μ) (hκ : μ ≤ κ)
    (hW : ClosedSequences (extension M A.w A.G) μ) (hsep : Separative Q) (hQ : ClosedBelow μ (univ : Set Q))
    (c : PairColoring κ.ord.toType) (hc : Coding.coloringGraph (vertex κ) c ∈ extension M A.w A.G) :
    ∃ (i : ℕ) (X : A.productLift.algebra), X ∉ A.seed.ideal ∧
      ∀ F : Finset κ.ord.toType, ↑F ⊆ X.1 →
        ∃ Y : A.productLift.algebra, Y.1 = gamma c i X.1 F ∧ Y ∉ A.seed.ideal := by
  apply A.extraction N₀ hj hP _ hreg hμ hκ hW hsep hQ c hc
  rw [hN]
  exact sameSubsets_of_weaklyAmenable A.model.separationReplacement A.kappaM N₀ hU

/-- The closure assertions in Section 3.2, applied in V[G]. -/
theorem closure {U : NormalMUltrafilter M (vertex κ)} (N₀ : TransitiveUltrapower U) (hN : N = SetFormula.target N₀)
    {V : Set ZFSet.{u}} {μ : Cardinal.{u}} (hμ : μ ≤ κ) (hm : ClosedSequencesIn V M μ)
    (hn : NoNewSequences V μ) (hmV : ∃ a ∈ V, ∀ x ∈ M, x ∈ a) (hq : InternallyClosed N A.v μ) :
    ClosedSequences (extension M A.w A.G) μ ∧ ClosedBelow μ (univ : Set Q) := by
  have hcl := closedSequences_of_noNew hm hn hmV
  have hclN : ClosedSequences N μ := by
    rw [hN]
    exact closedSequences_ultrapower A.model A.kappaM N₀ (hN ▸ A.target.separationReplacement) hμ hcl
  exact ⟨closedSequences_extension A.model (A.poset.conditions ⊤) (A.groundGeneric.top_mem A.poset) hcl,
    closedBelow_of_internal hclN A.tailPoset.conditions hq⟩

/-- Lemma 5.4. In V[G], W is closed under short sequences, I is μ-complete,
and the sets whose Boolean value is a condition are closed and dense under inclusion. -/
theorem closedDense {U : NormalMUltrafilter M (vertex κ)} (N₀ : TransitiveUltrapower U) (hN : N = SetFormula.target N₀)
    (hj : ∀ (a : M), (A.j a).1 = N₀.j A.model.separationReplacement A.kappaM a.1 a.2)
    {V : Set ZFSet.{u}} {μ : Cardinal.{u}} (hμ : μ ≤ κ) (hm : ClosedSequencesIn V M μ)
    (hn : NoNewSequences V μ) (hmV : ∃ a ∈ V, ∀ x ∈ M, x ∈ a) (hq : InternallyClosed N A.v μ)
    (hsep : Separative Q) :
    let D := {a : A.productLift.algebra | a ∉ A.seed.ideal ∧ A.seed.seedValue a ∈ range (iota (P := Q))}
    ClosedSequences (extension M A.w A.G) μ ∧ CompleteOn _ A.seed.ideal μ ∧
      (∀ a : A.productLift.algebra, a ∉ A.seed.ideal → ∃ b ∈ D, b ≤ a) ∧ ClosedBelow μ D := by
  obtain ⟨hW,hQ⟩ := A.closure N₀ hN hμ hm hn hmV hq
  exact ⟨hW,completeOn_of_closedSequences A.seed.ops.toSetOperations ordinalValue_injective A.seed.carrier_mem
    hW A.seed.ideal (A.seed.completeOnSequences hμ),A.seed.closedDense hμ hW hsep hQ (A.principal N₀ hj hsep)⟩

/-- Local extraction from weak amenability, ground closure, and the no-new-sequences hypothesis. -/
theorem extraction_of_groundClosure {U : NormalMUltrafilter M (vertex κ)} (N₀ : TransitiveUltrapower U)
    (hN : N = SetFormula.target N₀) (hU : U.WeaklyAmenable)
    (hj : ∀ (a : M), (A.j a).1 = N₀.j A.model.separationReplacement A.kappaM a.1 a.2)
    (hP : Hereditary M (vertex κ) (ZFSet.range A.w)) {V : Set ZFSet.{u}} {μ : Cardinal.{u}}
    (hreg : κ.IsRegular) (hu : ℵ₀ < μ) (hμ : μ ≤ κ) (hm : ClosedSequencesIn V M μ)
    (hn : NoNewSequences V μ) (hmV : ∃ a ∈ V, ∀ x ∈ M, x ∈ a) (hq : InternallyClosed N A.v μ) (hsep : Separative Q)
    (c : PairColoring κ.ord.toType) (hc : Coding.coloringGraph (vertex κ) c ∈ extension M A.w A.G) :
    ∃ (i : ℕ) (X : A.productLift.algebra), X ∉ A.seed.ideal ∧
      ∀ F : Finset κ.ord.toType, ↑F ⊆ X.1 →
        ∃ Y : A.productLift.algebra, Y.1 = gamma c i X.1 F ∧ Y ∉ A.seed.ideal := by
  obtain ⟨hW,hQ⟩ := A.closure N₀ hN hμ hm hn hmV hq
  exact A.extraction_of_weaklyAmenable N₀ hN hU hj hP hreg hu hμ hW hsep hQ c hc

end ProductFactorization
end
end Forcing
