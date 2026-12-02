import StationaryPH.Levy.SmallPreservationLift

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {κ : Cardinal.{u}} {s : ZFSet.{u}}

private theorem reindexGraph {f : s.toSet → ZFSet.{u}} :
    graph Subtype.val f = graph (groundElement s) (fun i => f ((equivShrink _).symm i)) := by
  apply ZFSet.ext; intro z; rw [graph,graph,ZFSet.mem_range,ZFSet.mem_range]
  exact ⟨fun ⟨x,h⟩ => ⟨equivShrink _ x,by simpa only [groundElement,Equiv.symm_apply_apply] using h⟩,
    fun ⟨i,h⟩ => ⟨(equivShrink _).symm i,h⟩⟩

/-- The graph of the ground ultrapower embedding is in V. -/
theorem normalEmbedding_graph_mem (v : ZFCMinus V) (hm : s ∈ V) (m : ZFCMinus s.toSet)
    (hk : kappaSet κ ∈ s.toSet) (U : NormalMUltrafilter s.toSet (vertex κ)) (uV : UltrafilterIn V U)
    (wf : WellFounded U.rel) : graph (fun x : s.toSet => x.1) (fun x => (normalEmbedding m hk U wf x).1) ∈ V := by
  let N := normalUltrapower m hk U wf
  let σ (i : Shrink.{u} s.toSet) := GroundUltrapower.rep m hk ((equivShrink _).symm i)
  have sur := (GroundUltrapower.rep_surjective m hk).comp (equivShrink s.toSet).symm.surjective
  let r (i j) := U.rel (σ i) (σ j)
  have hr : WellFounded r := InvImage.wf σ wf
  obtain ⟨R,hR⟩ := GroundUltrapower.relation_mem m hk U v hm uV
  let C := graph (groundElement s) (Extraction.InternalSets.collapse r hr)
  have hD : ZFSet.range (groundElement s) ∈ V := (range_groundElement s).symm ▸ hm
  have hC : C ∈ V := v.collapse_graph_mem (groundElement s) hD hr R (fun i j => hR _ _)
  have eval (i) : Extraction.InternalSets.collapse r hr i = N.val (σ i) := collapse_eq hr (N.val ∘ σ)
    (fun b c => (N.mem_iff _ _).symm) (fun _ _ hz => by
      obtain ⟨f,he⟩ := N.transitive hz; obtain ⟨b,rfl⟩ := sur f; exact ⟨b,he⟩) i
  have hd : ZFSet.range (vertex κ) ∈ s.toSet := (range_eq_subsetCode _).symm ▸ hk
  let ρ : Bool → V := Bool.rec (⟨ZFSet.range (vertex κ),v.transitive hm hd⟩ : V) ⟨s,hm⟩
  let φ : Fml (Unit ⊕ (Unit ⊕ Bool)) := isMem (.inr (.inl ())) (.inr (.inr true)) ⊓
    allIn (.inr (.inr false)) fun i x => isValue (i (.inl ())) (i (.inr (.inl ()))) x
  have phi (x y : V) : φ.Realize (relationEnv x y ρ) ↔ y.1 ∈ s ∧ ∀ i : κ.ord.toType, x.1 = valueAt y.1 (vertex κ i) := by
    simp only [φ,Language.Formula.realize_inf,realize_isMem,realize_allIn v.transitive,
      realize_isValue v.transitive,extend,Sum.elim_inl,Sum.elim_inr]
    change (y.1 ∈ s ∧ ∀ z ∈ ZFSet.range (vertex κ), x.1 = valueAt y.1 z) ↔ _
    exact and_congr_right (fun _ => ⟨fun h i => h _ (ZFSet.mem_range.2 ⟨i,rfl⟩),fun h _ hz => by
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hz; exact h i⟩)
  obtain ⟨F,hF,hc⟩ := v.uniformize φ ρ ⟨s,hm⟩ (by
    intro x hx
    let f := TransitiveUltrapower.const m.separationReplacement hd x.1 hx
    exact ⟨⟨graph (vertex κ) f.1,v.transitive hm f.2⟩,(phi _ _).2 ⟨f.2,fun i => (valueAt_graph (f := f.1) ordinalValue_injective i).symm⟩⟩)
  let t (i : Shrink.{u} s.toSet) := (equivShrink _).symm i
  let x (i) := (t i).1
  let g := graph Subtype.val (fun a : s.toSet => (F a).1)
  have hi : Function.Injective (groundElement s) := Subtype.val_injective.comp (equivShrink _).symm.injective
  have val (i : Shrink.{u} s.toSet) :
      valueAt C (valueAt g (x i)) = (normalEmbedding m hk U wf (t i)).1 := by
    have h := (phi _ _).1 (hc (t i))
    let a : s.toSet := ⟨(F (t i)).1,h.1⟩
    let b := equivShrink _ a
    have hb : groundElement s b = a.1 := by simp [b,groundElement]
    rw [show valueAt g (x i) = a.1 from valueAt_graph Subtype.val_injective (t i),← hb,valueAt_graph hi,eval]
    apply congrArg N.val
    apply Subtype.ext; funext ξ
    change valueAt ((equivShrink _).symm (equivShrink _ a)).1 (vertex κ ξ) = x i
    simpa only [Equiv.symm_apply_apply] using (h.2 ξ).symm
  rw [reindexGraph]
  have h := v.termImage_mem (v := x) hD (Term.pair .input (.app (.param hC) (.app (.param hF) .input)))
  change ZFSet.range (fun i => ZFSet.pair (x i) (valueAt C (valueAt g (x i)))) ∈ V at h
  simpa only [val] using h

end
end Levy
