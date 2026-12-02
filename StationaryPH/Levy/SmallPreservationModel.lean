import StationaryPH.Levy.SmallPreservationMeasure
import StationaryPH.Levy.SmallPreservationClosure

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V M : Set ZFSet.{u}} {κ Λ : Cardinal.{u}} {P : Type u} [Preorder P] [OrderTop P]
variable {w : P → ZFSet.{u}} {G : Set P}

theorem hereditary_mono_index (v : ZFCMinus V) (hlt : κ < Λ) {z : ZFSet.{u}}
    (hz : Hereditary V (vertex κ) z) : Hereditary V (vertex Λ) z := by
  obtain ⟨S,_,f,_,hg,root,ht⟩ := hz
  let e := Ordinal.principalSegToType (ord_lt_ord.2 hlt)
  let i : S ↪ Λ.ord.toType := (Function.Embedding.subtype _).trans e.toRelEmbedding.toEmbedding
  have F : Enumeration V (vertex Λ) f := ⟨i,by
    have he (x : S) : vertex Λ (i x) = vertex κ x.1 := ordinalValue_principal e x.1
    simpa only [graph,Function.comp_apply,he] using hg⟩
  exact F.hereditary v z root ht

private def modelFromCarrier {T : Set ZFSet.{u}} (S : ZFSet.{u}) (hS : S ∈ V) (he : S.toSet = T)
    (index : ∃ f : Λ.ord.toType ≃ Shrink.{u} S.toSet, graph (vertex Λ) (groundElement S ∘ f) ∈ V)
    (m : ZFCMinus T) (hk : kappaSet Λ ∈ T) (inc : T ↪ₑ[setLanguage] hereditarySets V Λ.ord.toType)
    (hi : ∀ x, (inc x).1 = x.1) (cl : ClosedSequencesIn V T Λ) (U : NormalMUltrafilter T (vertex Λ))
    (hU : UltrafilterIn V U) (complete : ∀ δ : Ordinal.{u}, δ < Λ.ord → ∀ A : δ.toType → Set Λ.ord.toType,
      graph ordinalValue (fun i => subsetCode (vertex Λ) (A i)) ∈ T →
      (∀ i, A i ∈ U.filter) → (⋂ i, A i) ∈ U.filter) :
    {B : WeakCompactModel V Λ // B.carrier = S} := by
  subst T
  exact ⟨⟨S,hS,index,m,hk,inc,hi,cl,U,hU,complete⟩,rfl⟩

/-- The normal measure, elementarity and closure of the lifted model over the small forcing. -/
theorem WeakCompactModel.extension_of_hereditaryLT (B : WeakCompactModel V Λ)
    (v : ZFCMinus V) (hΛ : Λ.IsRegular) (hu : ℵ₀ < Λ)
    (pV : PosetIn V w) (pM : PosetIn B.carrier.toSet w) (hw : Function.Injective w)
    (hs : HereditarilyLT Λ (ZFSet.range w)) (gen : GenericOver V w G)
    (enumeration : ∀ S ∈ extension V w G, S.toSet = extension B.carrier.toSet w G →
      ∃ f : Λ.ord.toType ≃ Shrink.{u} S.toSet, graph (vertex Λ) (groundElement S ∘ f) ∈ extension V w G) :
    ∃ B' : WeakCompactModel (extension V w G) Λ, B'.carrier.toSet = extension B.carrier.toSet w G := by
  let T := extension B.carrier.toSet w G
  let W := extension V w G
  let m := B.model
  have gM : GenericOver B.carrier.toSet w G := ⟨gen.up,gen.dir,fun D hD => gen.meets D (v.transitive B.mem_ground hD)⟩
  have tm := pM.extension_zfc m hw gM
  have wm := pV.extension_zfc v hw gen
  have ht := gM.top_mem pM
  have ground := ground_subset_extension m (pM.conditions ⊤) ht
  obtain ⟨wf,⟨J⟩⟩ := B.lift_hereditaryLT v hu pM hw hs gen
  let N := normalUltrapower m B.kappa_mem B.U wf
  let j := normalEmbedding m B.kappa_mem B.U wf
  have t : Transitive (target N) := target_transitive N
  have mv : kappaSet Λ ∈ (j ⟨_,B.kappa_mem⟩).1 := normalEmbedding_moved m B.kappa_mem B.U wf
  have seed := t (j ⟨_,B.kappa_mem⟩).2 mv
  have hω : ZFSet.omega ∈ kappaSet Λ := by
    change ZFSet.omega ∈ subsetCode (vertex Λ) univ
    rw [← range_eq_subsetCode]; exact omega_mem_ordinalSet hu
  have n := m.ofElementary j t (t seed hω)
  have fixed (x) (hx : vertex Λ x ∈ B.carrier.toSet) : (j ⟨_,hx⟩).1 = vertex Λ x := normalEmbedding_fixed m B.kappa_mem B.U wf x hx
  have fixed' (y : ZFSet.{u}) (hy : y ∈ ordinalSet Λ) : Elementary.map j y = y := by
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hy
    have h := m.transitive B.kappa_mem (mem_subsetCode.2 ⟨i,trivial,rfl⟩)
    exact (Elementary.map_val j h).trans (fixed i h)
  have fix {a : ZFSet.{u}} (ha : a ∈ B.carrier.toSet) (hh : HereditarilyLT Λ a) : (j ⟨a,ha⟩).1 = a :=
    (Elementary.map_val j ha).symm.trans (fixed_of_hereditaryLT m n j fixed' hh ha)
  have pc := fix pM.carrier hs
  have po := fix pM.order (hs.order hu.le)
  have pt (q : P) := fix (pM.conditions q) (hs.mem (ZFSet.mem_range.2 ⟨q,rfl⟩))
  let pN : PosetIn (target N) w := ⟨fun q => pt q ▸ (j ⟨_,pM.conditions q⟩).2,
    pc ▸ (j ⟨_,pM.carrier⟩).2,po ▸ (j ⟨_,pM.order⟩).2⟩
  have gN := GroundUltrapower.generic_target m B.kappa_mem B.U v B.mem_ground B.ultrafilter_mem wf gen
  have val (a : B.carrier.toSet) : Elementary.map J.embedding a.1 = (j a).1 :=
    (Elementary.map_val _ (ground a.2)).trans (J.ground m n (pM.conditions ⊤) (pt ⊤) ht (gN.top_mem pN) a _)
  let E : SeedEmbedding T (extension (target N) w G) Λ :=
    ⟨tm,pN.extension_zfc n hw gN,J.embedding,ground B.kappa_mem,fun i => by
      have hi := m.transitive B.kappa_mem (mem_subsetCode.2 ⟨i,trivial,rfl⟩)
      exact (val ⟨_,hi⟩).trans (fixed i hi),by rw [val ⟨_,B.kappa_mem⟩]; exact mv⟩
  obtain ⟨S,hS,eqS⟩ := materialExtension v B.mem_ground pV hw gen
  obtain ⟨r,hr,ev⟩ := materialLift v m t B.mem_ground pV pM j pc
    (normalEmbedding_graph_mem v B.mem_ground m B.kappa_mem B.U B.ultrafilter_mem wf) hw gen J
  obtain ⟨i,hi⟩ := B.cardinality
  have L := closedSequencesIn_small_extension v B.mem_ground m hΛ B.kappa_mem B.closed i hi pV pM hw gen
    hs.self
  have hK : ordinalSet Λ ∈ V := v.transitive B.mem_ground (show ordinalSet Λ ∈ B.carrier from by change ZFSet.range (vertex Λ) ∈ B.carrier; rw [range_eq_subsetCode]; exact B.kappa_mem)
  obtain ⟨inc,hinc⟩ := elementary_hereditary_extension hΛ.1 v m hw pV pM hK (hs.internal v hΛ.1 hK pV.carrier) B.inclusion B.inclusion_val gen
  let B' := modelFromCarrier S hS eqS (enumeration S hS eqS) tm (ground B.kappa_mem) inc hinc L E.measure
    (E.material wm hS eqS hr ev) E.complete
  exact ⟨B'.1,(congrArg ZFSet.toSet B'.2).trans eqS⟩

theorem WeakCompactModel.extension_of_enumeration (B : WeakCompactModel V Λ)
    (v : ZFCMinus V) (hΛ : Λ.IsRegular) (hk : ℵ₀ ≤ κ) (hlt : κ < Λ) (_kV : ordinalSet κ ∈ V)
    (pV : PosetIn V w) (pM : PosetIn B.carrier.toSet w) (hw : Function.Injective w)
    (hs : Hereditary V (vertex κ) (ZFSet.range w)) (gen : GenericOver V w G)
    (enumeration : ∀ S ∈ extension V w G, S.toSet = extension B.carrier.toSet w G →
      ∃ f : Λ.ord.toType ≃ Shrink.{u} S.toSet, graph (vertex Λ) (groundElement S ∘ f) ∈ extension V w G) :
    ∃ B' : WeakCompactModel (extension V w G) Λ, B'.carrier.toSet = extension B.carrier.toSet w G :=
  B.extension_of_hereditaryLT v hΛ (hk.trans_lt hlt) pV pM hw (.of_hereditary hlt hs) gen enumeration

end
end Levy
