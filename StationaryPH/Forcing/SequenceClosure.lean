import StationaryPH.Forcing.ProductNameCodes
import StationaryPH.WeakAmenability

namespace Forcing
open Set Cardinal FirstOrder Extraction Extraction.InternalSets SetFormula
universe u
noncomputable section

/-- Closure of M under the sequences of length less than μ that are in V. -/
def ClosedSequencesIn (V M : Set ZFSet.{u}) (μ : Cardinal.{u}) : Prop :=
  ∀ δ : Ordinal.{u}, δ < μ.ord → ∀ f : δ.toType → ZFSet.{u},
    (∀ i, f i ∈ M) → graph ordinalValue f ∈ V → graph ordinalValue f ∈ M

/-- Every sequence of length less than μ with range in a ground-model set is in V. -/
def NoNewSequences (V : Set ZFSet.{u}) (μ : Cardinal.{u}) : Prop :=
  ∀ δ : Ordinal.{u}, δ < μ.ord → ∀ f : δ.toType → ZFSet.{u},
    ∀ a ∈ V, (∀ i, f i ∈ a) → graph ordinalValue f ∈ V

theorem closedSequences_of_noNew {V M : Set ZFSet.{u}} {μ : Cardinal.{u}}
    (hm : ClosedSequencesIn V M μ) (hn : NoNewSequences V μ)
    (hM : ∃ a ∈ V, ∀ x ∈ M, x ∈ a) : ClosedSequences M μ := by
  obtain ⟨a,ha,h⟩ := hM
  exact fun δ hd f hf => hm δ hd f hf (hn δ hd f a ha (fun i => h _ (hf i)))

/-- The class M[G] is closed under short sequences when short ground-name sequences are in M. -/
theorem closedSequences_extension {M : Set ZFSet.{u}} {P : Type u} [Top P]
    {w : P → ZFSet.{u}} {G : Set P} (modM : ZFCMinus M) (ht : w ⊤ ∈ M) (hg : ⊤ ∈ G)
    {μ : Cardinal.{u}} (hm : ClosedSequences M μ) : ClosedSequences (extension M w G) μ := by
  intro δ hd f hf
  choose τ hτ hval using hf
  let a (i : δ.toType) := (check (ordinalValue i)).orderedPair (τ i)
  let σ : Name P := .mk δ.toType a (fun _ => ⊤)
  have hgτ := hm δ hd (fun i => (τ i).code w) hτ
  have idx (i : δ.toType) : ordinalValue i ∈ M :=
    (coordinates_mem modM.transitive hgτ (pair_mem_graph.2 ⟨i,rfl,rfl⟩)).1
  have un {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) : unorderedPairCode (w ⊤) x y ∈ M :=
    modM.pair_mem (modM.pairCode_mem hx ht) (modM.pairCode_mem hy ht)
  have ha (i : δ.toType) : ZFSet.pair ((a i).code w) (w ⊤) ∈ M := by
    apply modM.pairCode_mem _ ht
    rw [show a i = _ from rfl,Name.orderedPair_code]
    have hc := modM.checkCode_mem w ht (idx i)
    exact un (un hc hc) (un hc (hτ i))
  have hσ := modM.separationReplacement.range_mem (hm δ hd _ ha)
  rw [graphRange_graph] at hσ
  refine ⟨σ,hσ,?_⟩
  apply ZFSet.ext; intro z
  rw [show σ.val G = _ from rfl,Name.val,ZFSet.mem_range,graph,ZFSet.mem_range]
  have hv (i : δ.toType) : (a i).val G = ZFSet.pair (ordinalValue i) (f i) := by
    rw [show a i = _ from rfl,Name.val_orderedPair _ _ hg,val_check hg,hval]
  exact ⟨fun ⟨i,hi⟩ => ⟨i.1,(hv i).symm.trans hi⟩,fun ⟨i,hi⟩ => ⟨⟨i,hg⟩,(hv i).trans hi⟩⟩

/-- A sequence with a sequence of representatives in M is in Ult(M,U). -/
theorem graph_mem_ultrapower_of_representatives {κ μ : Cardinal.{u}} {M : Set ZFSet.{u}} (modM : ZFCMinus M)
    (hK : ZFSet.range (vertex κ) ∈ M) {U : NormalMUltrafilter M (vertex κ)} (N : TransitiveUltrapower U)
    (ops : SeparationReplacement (target N)) (hμ : μ ≤ κ) {δ : Ordinal.{u}} (hd : δ < μ.ord)
    (f : δ.toType → ZFSet.{u}) (g : δ.toType → InternalFunction M (vertex κ))
    (hg : ∀ i, N.val (g i) = f i) (hF : graph ordinalValue (fun i => graph (vertex κ) (g i).1) ∈ M) :
    graph ordinalValue f ∈ target N := by
  let v := vertex κ
  let j := elementaryEmbedding N modM modM.separationReplacement hK ordinalValue_injective
  let e := Ordinal.principalSegToType (hd.trans_le (Cardinal.ord_le_ord.2 hμ))
  have point (i : κ.ord.toType) : v i ∈ M := modM.transitive hK (ZFSet.mem_range.2 ⟨_,rfl⟩)
  have hj (i : κ.ord.toType) : Elementary.map j (v i) = v i :=
    (Elementary.map_val _ (point i)).trans (N.fixed modM.separationReplacement hK i)
  have idx (i : δ.toType) : ordinalValue i ∈ M := ordinalValue_principal e i ▸ point (e i)
  have hidx (i : δ.toType) : Elementary.map j (ordinalValue i) = ordinalValue i :=
    ordinalValue_principal e i ▸ hj (e i)
  have hD : ZFSet.range (ordinalValue (K := δ.toType)) ∈ target N := by
    rw [range_ordinalValue_principal e,← N.fixed modM.separationReplacement hK e.top]
    exact ⟨_,rfl⟩
  have hk : kappaSet κ ∈ target N := ⟨_,N.identity_eq modM.separationReplacement hK⟩
  let F := graph ordinalValue (fun i => graph v (g i).1)
  let J := Elementary.map j F
  have hJ : J ∈ target N := by change Elementary.map j F ∈ _; rw [Elementary.map_val j hF]; exact (j ⟨_,hF⟩).2
  have eval (i : δ.toType) : valueAt (valueAt J (ordinalValue i)) (kappaSet κ) = f i := by
    have h := Elementary.map_valueAt j modM.separationReplacement ops hF (idx i)
    rw [hidx,valueAt_graph ordinalValue_injective,Elementary.map_val _ (g i).2] at h
    change valueAt (valueAt (Elementary.map j F) (ordinalValue i)) _ = _
    rw [← h,show kappaSet κ = _ from (N.identity_eq modM.separationReplacement hK).symm]
    exact (N.eval_identity (hM := modM.separationReplacement) (hK := hK) ordinalValue_injective (g i)).trans (hg i)
  have h := ops.image_mem hD (Term.pair .input (Term.app (Term.app (.param hJ) .input) (.param hk)))
  simpa only [eval] using h

/-- Closure of Ult(M,U) under short sequences. A sequence of representatives is in M.
Evaluate its image at i and then at the seed κ. -/
theorem closedSequences_ultrapower {κ μ : Cardinal.{u}} {M : Set ZFSet.{u}} (modM : ZFCMinus M)
    (hK : ZFSet.range (vertex κ) ∈ M) {U : NormalMUltrafilter M (vertex κ)} (N : TransitiveUltrapower U)
    (ops : SeparationReplacement (target N)) (hμ : μ ≤ κ) (hm : ClosedSequences M μ) :
    ClosedSequences (target N) μ := by
  intro δ hd f hf
  choose g hg using hf
  exact graph_mem_ultrapower_of_representatives modM hK N ops hμ hd f g hg (hm δ hd _ (fun i => (g i).2))

/-- All descending sequences of conditions of Q that are in N have lower bounds. -/
def InternallyClosed {Q : Type u} [Preorder Q] (N : Set ZFSet.{u}) (w : Q → ZFSet.{u}) (μ : Cardinal.{u}) :=
  ∀ δ : Ordinal.{u}, 0 < δ → δ < μ.ord → ∀ f : δ.toType → Q,
    graph ordinalValue (w ∘ f) ∈ N → Antitone f → ∃ q, ∀ i, q ≤ f i

theorem closedBelow_of_internal {N : Set ZFSet.{u}} {Q : Type u} [Preorder Q] {w : Q → ZFSet.{u}}
    {μ : Cardinal.{u}} (hn : ClosedSequences N μ) (hw : ∀ q, w q ∈ N) (hq : InternallyClosed N w μ) :
    ClosedBelow μ (univ : Set Q) := by
  intro δ hδ hd f ha _
  obtain ⟨q,h⟩ := hq δ hδ hd f (hn δ hd _ (fun i => hw (f i))) ha
  exact ⟨q,trivial,h⟩

end
end Forcing
