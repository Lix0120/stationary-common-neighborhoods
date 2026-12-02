import StationaryPH.NormalUltrapower
import StationaryPH.Forcing.SequenceDecisions

namespace Forcing.SetFormula
open Set Cardinal FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {κ : Cardinal.{u}} {V : Set ZFSet.{u}} {m : ZFSet.{u}}

/-- A material code in V for U on the subsets of κ in M. -/
def UltrafilterIn (V : Set ZFSet.{u}) {M : Set ZFSet.{u}} {K : Type u} [LinearOrder K]
    {v : K → ZFSet.{u}} (U : NormalMUltrafilter M v) : Prop :=
  ∃ u ∈ V, ∀ A : Set K, subsetCode v A ∈ M → (subsetCode v A ∈ u ↔ A ∈ U.filter)

namespace GroundUltrapower

variable (M : ZFCMinus m.toSet) (hk : kappaSet κ ∈ m.toSet)
    (U : NormalMUltrafilter m.toSet (vertex κ))

include hk in
private theorem domain_mem : ZFSet.range (vertex κ) ∈ m.toSet := (range_eq_subsetCode _).symm ▸ hk

/-- Evaluation of a set in M at each index below κ. Every internal function on κ has a representative given by its graph. -/
def rep (b : m.toSet) : InternalFunction m.toSet (vertex κ) :=
  InternalFunction.ofTerm M.separationReplacement (domain_mem hk) (.app (.param b.2) .input)

theorem rep_surjective : Function.Surjective (rep M hk) := fun f =>
  ⟨⟨graph (vertex κ) f.1,f.2⟩,Subtype.ext (funext (fun i => valueAt_graph ordinalValue_injective i))⟩

/-- The truth set for membership of the two representatives. -/
def comparison (b c : ZFSet.{u}) : Set κ.ord.toType := {i | valueAt b (vertex κ i) ∈ valueAt c (vertex κ i)}

include M hk in
theorem comparison_mem (b c : m.toSet) : subsetCode (vertex κ) (comparison b.1 c.1) ∈ m.toSet :=
  M.separationReplacement.sep_mem (domain_mem hk) (.app (.param b.2) .input) (.app (.param c.2) .input)

private def compareAt {α : Type} (b c x : α) : Fml α :=
  withValues (isMem (Sum.inr false : Empty ⊕ Bool) (.inr true)) x Empty.elim (Bool.rec b c)

private theorem realize_compareAt {α : Type} (v : ZFCMinus V) (ρ : α → V) (b c x : α) :
    (compareAt b c x).Realize ρ ↔ valueAt (ρ b).1 (ρ x).1 ∈ valueAt (ρ c).1 (ρ x).1 := by
  rw [compareAt,realize_withValues v.separationReplacement,realize_isMem]; rfl

def comparisonF {α : Type} (b c k s : α) : Fml α := isSubset s k ⊓
  allIn k fun j x => (isMem x (j s)).iff (compareAt (j b) (j c) x)

theorem realize_comparisonF {α : Type} (v : ZFCMinus V) (ρ : α → V) (b c k s : α)
    (hK : (ρ k).1 = ZFSet.range (vertex κ)) : (comparisonF b c k s).Realize ρ ↔
      (ρ s).1 = subsetCode (vertex κ) (comparison (ρ b).1 (ρ c).1) := by
  simp only [comparisonF,Language.Formula.realize_inf,realize_isSubset v.transitive,realize_allIn v.transitive,
    Language.Formula.realize_iff,realize_isMem,realize_compareAt v,extend,Sum.elim_inl,Sum.elim_inr,hK]
  constructor
  · rintro ⟨sub,agree⟩; apply ZFSet.ext; intro z; rw [mem_subsetCode]
    constructor
    · intro hz
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 (sub hz)
      exact ⟨i,(agree _ (ZFSet.mem_range.2 ⟨i,rfl⟩)).1 hz,rfl⟩
    · rintro ⟨i,h,rfl⟩; exact (agree _ (ZFSet.mem_range.2 ⟨i,rfl⟩)).2 h
  · intro he; rw [he]; refine ⟨?_,?_⟩
    · intro z hz; obtain ⟨i,_,rfl⟩ := mem_subsetCode.1 hz; exact ZFSet.mem_range.2 ⟨i,rfl⟩
    · intro z hz; obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hz
      exact val_mem_subsetCode ordinalValue_injective

/-- The material membership relation modulo U on representatives in m is in V. -/
theorem relation_mem (v : ZFCMinus V) (hm : m ∈ V) (uV : UltrafilterIn V U) :
    ∃ R : V, ∀ b c : m.toSet, ZFSet.pair b.1 c.1 ∈ R.1 ↔ U.rel (rep M hk b) (rep M hk c) := by
  obtain ⟨u,hu,hU⟩ := uV
  let k : V := ⟨ZFSet.range (vertex κ),v.transitive hm (domain_mem hk)⟩
  let φ : Fml (Unit ⊕ (Unit ⊕ Bool)) := exIn (.inr (.inr true)) fun j s =>
    comparisonF (j (.inl ())) (j (.inr (.inl ()))) (j (.inr (.inr false))) s
  let θ : Bool → V := Bool.rec k (⟨u,hu⟩ : V)
  obtain ⟨R,_,hR⟩ := InternalDescent.separatePairs v ⟨m,hm⟩ ⟨m,hm⟩ φ θ
  refine ⟨R,fun b c => (hR ⟨b.1,v.transitive hm b.2⟩ ⟨c.1,v.transitive hm c.2⟩ b.2 c.2).trans ?_⟩
  rw [show φ = _ from rfl,realize_exIn v.transitive]
  let ρ := relationEnv (⟨b.1,v.transitive hm b.2⟩ : V) ⟨c.1,v.transitive hm c.2⟩ θ
  have hr (s : V) := realize_comparisonF v (extend ρ s) (.inl (.inl ())) (.inl (.inr (.inl ()))) (.inl (.inr (.inr false))) (.inr ()) (show k.1 = _ from rfl)
  have H := hU (comparison b.1 c.1) (comparison_mem M hk b c)
  constructor
  · rintro ⟨s,hs,h⟩
    exact H.1 (((hr ⟨s,v.transitive hu hs⟩).1 h) ▸ hs)
  · intro h
    let S := subsetCode (vertex κ) (comparison b.1 c.1)
    have hs := H.2 h
    exact ⟨S,hs,(hr ⟨S,v.transitive hu hs⟩).2 rfl⟩

/-- The graph of the collapse on the material representatives of the ultrapower is in V. -/
theorem value_graph_mem (v : ZFCMinus V) (hm : m ∈ V) (uV : UltrafilterIn V U) (wf : WellFounded U.rel) :
    graph (groundElement m) (fun i => (normalUltrapower M hk U wf).val (rep M hk ((equivShrink m.toSet).symm i))) ∈ V := by
  let N := normalUltrapower M hk U wf
  let σ (i : Shrink.{u} m.toSet) := rep M hk ((equivShrink m.toSet).symm i)
  have sur : Function.Surjective σ := (rep_surjective M hk).comp (equivShrink m.toSet).symm.surjective
  let r (i j) := U.rel (σ i) (σ j)
  have hr : WellFounded r := InvImage.wf σ wf
  obtain ⟨R,hR⟩ := relation_mem M hk U v hm uV
  have hg := v.collapse_graph_mem (groundElement m) ((range_groundElement m).symm ▸ hm) hr R (fun i j => hR _ _)
  have eq (i) : collapse r hr i = N.val (σ i) := collapse_eq hr (N.val ∘ σ) (fun b c => (N.mem_iff _ _).symm)
    (fun _ _ hz => by obtain ⟨f,he⟩ := N.transitive hz; obtain ⟨b,rfl⟩ := sur f; exact ⟨b,he⟩) i
  exact (congrArg (graph (groundElement m)) (funext eq)) ▸ hg

/-- The transitive ultrapower target is a set of V, obtained by collapsing its material membership relation. -/
theorem target_mem (v : ZFCMinus V) (hm : m ∈ V) (uV : UltrafilterIn V U) (wf : WellFounded U.rel) :
    ∃ n ∈ V, n.toSet = target (normalUltrapower M hk U wf) := by
  let N := normalUltrapower M hk U wf
  let σ (i : Shrink.{u} m.toSet) := rep M hk ((equivShrink m.toSet).symm i)
  have sur : Function.Surjective σ := (rep_surjective M hk).comp (equivShrink m.toSet).symm.surjective
  let n := ZFSet.range (N.val ∘ σ)
  have h := value_graph_mem M hk U v hm uV wf
  have hn : n ∈ V := by simpa only [n,Function.comp_def,graphRange_graph] using v.graphRange_mem h
  refine ⟨n,hn,?_⟩
  ext z
  change z ∈ n ↔ ∃ f, N.val f = z
  rw [show n = _ from rfl,ZFSet.mem_range]
  exact ⟨fun ⟨i,hi⟩ => ⟨σ i,hi⟩,fun ⟨f,hf⟩ => by obtain ⟨i,rfl⟩ := sur f; exact ⟨i,hf⟩⟩

theorem target_subset (v : ZFCMinus V) (hm : m ∈ V) (uV : UltrafilterIn V U) (wf : WellFounded U.rel) :
    target (normalUltrapower M hk U wf) ⊆ V := by
  obtain ⟨n,hn,h⟩ := target_mem M hk U v hm uV wf
  intro z hz; exact v.transitive hn (show z ∈ n.toSet from h.symm ▸ hz)

theorem generic_target {P : Type u} [Preorder P] {w : P → ZFSet.{u}} {G : Set P}
    (v : ZFCMinus V) (hm : m ∈ V) (uV : UltrafilterIn V U) (wf : WellFounded U.rel) (gen : GenericOver V w G) :
    GenericOver (target (normalUltrapower M hk U wf)) w G :=
  ⟨gen.up,gen.dir,fun D hd => gen.meets D (target_subset M hk U v hm uV wf hd)⟩

end GroundUltrapower
end
end Forcing.SetFormula
