import StationaryPH.Levy.SmallPreservationGraph
import StationaryPH.Levy.SmallPreservationValues

namespace Levy
open Set Cardinal Filter FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {M N : Set ZFSet.{u}} {κ : Cardinal.{u}}

/-- A transitive elementary embedding with the indicated critical point and seed. -/
structure SeedEmbedding (M N : Set ZFSet.{u}) (κ : Cardinal.{u}) where
  source : ZFCMinus M
  target : ZFCMinus N
  emb : M ↪ₑ[setLanguage] N
  mem : kappaSet κ ∈ M
  fixed : ∀ i, Elementary.map emb (vertex κ i) = vertex κ i
  moved : kappaSet κ ∈ Elementary.map emb (kappaSet κ)

namespace SeedEmbedding
variable (J : SeedEmbedding M N κ)
private abbrev lift := Elementary.criticalLift J.emb J.source.separationReplacement J.target.separationReplacement J.mem J.fixed J.moved
private abbrev pos (A : Set κ.ord.toType) := kappaSet κ ∈ Elementary.map J.emb (subsetCode (vertex κ) A)
private abbrev internal (A : Set κ.ord.toType) := subsetCode (vertex κ) A ∈ M
include J in
private theorem coord (i : κ.ord.toType) : vertex κ i ∈ M := J.source.transitive J.mem (mem_subsetCode.2 ⟨i,trivial,rfl⟩)
private abbrev seed : N := ⟨kappaSet κ,J.target.transitive (J.emb ⟨_,J.mem⟩).2 ((Elementary.map_val _ J.mem) ▸ J.moved)⟩

private def filter : Filter κ.ord.toType where
  sets := {X | ∃ A, internal A ∧ J.pos A ∧ A ⊆ X}
  univ_sets := ⟨univ,J.mem,J.moved,Subset.rfl⟩
  sets_of_superset := fun ⟨A,hA,h,s⟩ t => ⟨A,hA,h,s.trans t⟩
  inter_sets := by
    rintro X Y ⟨A,hA,h,s⟩ ⟨B,hB,k,t⟩
    refine ⟨A ∩ B,?_,?_,inter_subset_inter s t⟩
    · change subsetCode (vertex κ) (A ∩ B) ∈ M
      exact (subsetCode_inter ordinalValue_injective A B).symm ▸ inter_mem_model J.source.separationReplacement hA hB
    · change kappaSet κ ∈ J.lift.map (subsetCode (vertex κ) (A ∩ B))
      rw [subsetCode_inter ordinalValue_injective,J.lift.inter hA hB]
      exact ZFSet.mem_inter.2 ⟨h,k⟩

private theorem mem_filter (A : Set κ.ord.toType) (hA : internal (M := M) A) : A ∈ J.filter ↔ J.pos A := by
  refine ⟨?_,fun h => ⟨A,hA,h,Subset.rfl⟩⟩
  rintro ⟨B,hB,h,t⟩
  apply J.lift.mono hB hA _ h
  intro z hz; obtain ⟨i,hi,rfl⟩ := mem_subsetCode.1 hz
  exact mem_subsetCode.2 ⟨i,t hi,rfl⟩

private theorem transfer {α : Type} (D S : M) (φ : Fml (Unit ⊕ α)) (ρ : α → M)
    (h : ∀ x : M, x.1 ∈ D.1 → (x.1 ∈ S.1 ↔ φ.Realize (Sum.elim (fun _ => x) ρ))) :
    ∀ x : N, x.1 ∈ (J.emb D).1 → (x.1 ∈ (J.emb S).1 ↔ φ.Realize (Sum.elim (fun _ => x) (J.emb ∘ ρ))) := by
  let ψ : Fml (Bool ⊕ α) := allSets fun i x => (isMem x (i (.inl false))).imp
    ((isMem x (i (.inl true))).iff (φ.relabel (Sum.elim (fun _ => x) (i ∘ Sum.inr))))
  have realize {W : Set ZFSet.{u}} (θ : Bool ⊕ α → W) : ψ.Realize θ ↔
      ∀ x : W, x.1 ∈ (θ (.inl false)).1 → (x.1 ∈ (θ (.inl true)).1 ↔ φ.Realize (Sum.elim (fun _ => x) (θ ∘ Sum.inr))) := by
    simp only [ψ,realize_allSets,Language.Formula.realize_imp,Language.Formula.realize_iff,realize_isMem,
      Language.Formula.realize_relabel,extend,Sum.elim_inl,Sum.elim_inr]
    apply forall_congr'; intro x
    have he : (Sum.elim θ (fun _ : Unit => x)) ∘ (Sum.elim (fun _ : Unit => Sum.inr ()) (Sum.inl ∘ Sum.inr)) =
        Sum.elim (fun _ => x) (θ ∘ Sum.inr) := by funext k; cases k <;> rfl
    rw [he]
  let θ := Sum.elim (Bool.rec D S) ρ
  exact (realize (J.emb ∘ θ)).1 ((J.emb.map_formula ψ θ).2 ((realize θ).2 h))

private theorem predicate {α : Type} (φ : Fml (Unit ⊕ α)) (ρ : α → M) (A : Set κ.ord.toType)
    (hA : ∀ i, i ∈ A ↔ φ.Realize (Sum.elim (fun _ => ⟨vertex κ i,J.coord i⟩) ρ)) :
    internal (M := M) A ∧ (A ∈ J.filter ↔ φ.Realize (Sum.elim (fun _ => J.seed) (J.emb ∘ ρ))) := by
  let D : M := ⟨_,J.mem⟩
  obtain ⟨S,hS⟩ := J.source.separate φ ρ D
  have eq : S.1 = subsetCode (vertex κ) A := by
    apply ZFSet.ext; intro z; rw [mem_subsetCode]
    constructor
    · intro h
      let x : M := ⟨z,J.source.transitive S.2 h⟩
      obtain ⟨hd,hp⟩ := (hS x).1 h
      obtain ⟨i,_,rfl⟩ := mem_subsetCode.1 hd
      exact ⟨i,(hA i).2 hp,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact (hS ⟨_,J.coord i⟩).2 ⟨mem_subsetCode.2 ⟨i,trivial,rfl⟩,(hA i).1 hi⟩
  have hs : internal (M := M) A := show subsetCode (vertex κ) A ∈ M from eq ▸ S.2
  refine ⟨hs,(J.mem_filter A hs).trans ?_⟩
  have H := J.transfer D S φ ρ (fun x hx => (hS x).trans (and_iff_right hx)) J.seed
    (show kappaSet κ ∈ (J.emb D).1 from (Elementary.map_val _ J.mem) ▸ J.moved)
  change kappaSet κ ∈ Elementary.map J.emb (subsetCode (vertex κ) A) ↔ _
  rwa [← eq,Elementary.map_val J.emb S.2]

/-- The normal measure derived from the seed κ. -/
def measure : NormalMUltrafilter M (vertex κ) where
  filter := J.filter
  proper := by
    refine ⟨fun hf => ?_⟩
    have e : internal (M := M) (∅ : Set κ.ord.toType) := by change subsetCode _ ∅ ∈ _; rw [subsetCode_empty]; exact J.source.empty_mem
    have H := (J.mem_filter ∅ e).1 (hf ▸ (show (∅ : Set κ.ord.toType) ∈ (⊥ : Filter _) from mem_bot))
    change kappaSet κ ∈ J.lift.map (subsetCode (vertex κ) ∅) at H
    rw [subsetCode_empty,J.lift.empty] at H
    exact ZFSet.not_mem_empty _ H
  decide := by
    intro A ha
    by_cases h : J.pos A
    · exact Or.inl ((J.mem_filter A ha).2 h)
    · have he : subsetCode (vertex κ) Aᶜ = kappaSet κ \ subsetCode (vertex κ) A := by
        rw [compl_eq_univ_diff,subsetCode_diff ordinalValue_injective]
      have hmem := J.source.diff_mem J.mem ha
      apply Or.inr; apply (J.mem_filter _ (show subsetCode (vertex κ) Aᶜ ∈ M from he.symm ▸ hmem)).2
      change kappaSet κ ∈ J.lift.map (subsetCode (vertex κ) Aᶜ)
      rw [he,J.lift.diff J.mem ha]; exact ZFSet.mem_diff.2 ⟨J.moved,h⟩
  tails := by
    intro a
    let ρ : Unit → M := fun _ => ⟨vertex κ a,J.coord a⟩
    have H := J.predicate (isMem (.inr ()) (.inl ())) ρ {x | a < x} (fun x => by rw [realize_isMem]; exact (ordinalValue_mem (a := a) (b := x)).symm)
    apply H.2.2
    change (J.emb ⟨_,J.coord a⟩).1 ∈ kappaSet κ
    rw [← Elementary.map_val J.emb (J.coord a),J.fixed a]
    exact mem_subsetCode.2 ⟨a,trivial,rfl⟩
  normal := by
    intro f hreg
    let g := graph (vertex κ) f.1
    let ρ : Unit → M := fun _ => ⟨g,f.2⟩
    let φ : Fml (Unit ⊕ Unit) := exSets fun i a => isValue a (i (.inr ())) (i (.inl ())) ⊓ isMem a (i (.inl ()))
    have rφ {T : Set ZFSet.{u}} (m : ZFCMinus T) (θ : Unit ⊕ Unit → T) :
        φ.Realize θ ↔ valueAt (θ (.inr ())).1 (θ (.inl ())).1 ∈ (θ (.inl ())).1 := by
      simp only [φ,realize_exSets,Language.Formula.realize_inf,realize_isValue m.transitive,realize_isMem,extend,
        Sum.elim_inl,Sum.elim_inr]
      exact ⟨fun ⟨a,h,ha⟩ => h ▸ ha,fun h => ⟨⟨_,valueAt_mem_model m.separationReplacement (θ _).2 (θ _).2⟩,rfl,h⟩⟩
    have H := J.predicate φ ρ {x | f.1 x ∈ vertex κ x} (fun i => by
      rw [rφ J.source]; change _ ↔ valueAt g (vertex κ i) ∈ _
      rw [valueAt_graph ordinalValue_injective]; rfl)
    have h := (rφ J.target _).1 (H.2.1 hreg)
    obtain ⟨a,_,hea⟩ := mem_subsetCode.1 h
    let θ : Bool → M := Bool.rec (⟨g,f.2⟩ : M) ⟨vertex κ a,J.coord a⟩
    let ψ : Fml (Unit ⊕ Bool) := isValue (.inr true) (.inr false) (.inl ())
    have A := J.predicate ψ θ {x | f.1 x = vertex κ a} (fun i => by
      rw [show ψ = _ from rfl,realize_isValue J.source.transitive]
      change _ ↔ vertex κ a = valueAt g (vertex κ i)
      rw [valueAt_graph ordinalValue_injective]; exact eq_comm)
    refine ⟨a,A.2.2 ?_⟩
    rw [show ψ = _ from rfl,realize_isValue J.target.transitive]
    change (J.emb ⟨_,J.coord a⟩).1 = valueAt (J.emb ⟨g,f.2⟩).1 (kappaSet κ)
    rw [← Elementary.map_val J.emb (J.coord a),J.fixed a]; exact hea

/-- The derived measure is κ-complete on sequences in the source. -/
theorem complete (δ : Ordinal.{u}) (hd : δ < κ.ord) (A : δ.toType → Set κ.ord.toType)
    (hg : graph ordinalValue (fun i => subsetCode (vertex κ) (A i)) ∈ M)
    (hA : ∀ i, A i ∈ J.measure.filter) : (⋂ i, A i) ∈ J.measure.filter := by
  let e := Ordinal.principalSegToType hd
  let d := ZFSet.range (ordinalValue (K := δ.toType))
  have hD : d ∈ M := by rw [show d = _ from range_ordinalValue_principal e]; exact J.coord e.top
  let g := graph ordinalValue (fun i => subsetCode (vertex κ) (A i))
  let θ : Bool → M := Bool.rec (⟨d,hD⟩ : M) ⟨g,hg⟩
  let ψ : Fml (Unit ⊕ Bool) := allIn (.inr false) fun l i => memEval (l (.inl ())) (l (.inr true)) i
  have rψ {T : Set ZFSet.{u}} (t : Transitive T) (ρ : Unit ⊕ Bool → T) :
      ψ.Realize ρ ↔ ∀ i ∈ (ρ (.inr false)).1, (ρ (.inl ())).1 ∈ valueAt (ρ (.inr true)).1 i := by
    simp only [ψ,realize_allIn t,realize_memEval t,extend,Sum.elim_inl,Sum.elim_inr]
  have H := J.predicate ψ θ (⋂ i, A i) (fun x => by
    rw [rψ J.source.transitive,mem_iInter]
    change (∀ i, x ∈ A i) ↔ ∀ z ∈ d, vertex κ x ∈ valueAt g z
    constructor
    · intro h z hz; obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hz
      rw [valueAt_graph ordinalValue_injective]; exact (val_mem_subsetCode ordinalValue_injective).2 (h i)
    · intro h i; have h' := h (ordinalValue i) (ZFSet.mem_range.2 ⟨i,rfl⟩)
      rw [valueAt_graph ordinalValue_injective] at h'; exact (val_mem_subsetCode ordinalValue_injective).1 h')
  apply H.2.2
  rw [rψ J.target.transitive]
  change ∀ i ∈ (J.emb ⟨d,hD⟩).1, kappaSet κ ∈ valueAt (J.emb ⟨g,hg⟩).1 i
  have fixd : (J.emb ⟨d,hD⟩).1 = d := (Elementary.map_val J.emb hD).symm.trans
    (by rw [show d = _ from range_ordinalValue_principal e]; exact J.fixed e.top)
  rw [fixd]
  intro z hz; obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hz
  have hi : ordinalValue i ∈ M := J.source.transitive hD (ZFSet.mem_range.2 ⟨i,rfl⟩)
  have fixi : Elementary.map J.emb (ordinalValue i) = ordinalValue i :=
    ordinalValue_principal e i ▸ J.fixed (e i)
  have he := Elementary.map_valueAt J.emb J.source.separationReplacement J.target.separationReplacement hg hi
  have ev : valueAt g (ordinalValue i) = subsetCode (vertex κ) (A i) := valueAt_graph ordinalValue_injective i
  rw [ev,fixi,Elementary.map_val J.emb hg] at he
  rw [← he]
  exact (J.mem_filter (A i) (show subsetCode (vertex κ) (A i) ∈ M from ev ▸ valueAt_mem_model J.source.separationReplacement hg hi)).1 (hA i)

/-- A material graph for the embedding gives a material code for its derived measure. -/
theorem material {V : Set ZFSet.{u}} (v : ZFCMinus V) {s r : ZFSet.{u}} (hs : s ∈ V)
    (hm : s.toSet = M) (hr : r ∈ V) (he : ∀ x : M, valueAt r x.1 = (J.emb x).1) :
    UltrafilterIn V J.measure := by
  have hk : kappaSet κ ∈ s := show kappaSet κ ∈ s.toSet from hm.symm ▸ J.mem
  let ρ : Bool → V := Bool.rec (⟨kappaSet κ,v.transitive hs hk⟩ : V) ⟨r,hr⟩
  let u := s.sep (fun a => kappaSet κ ∈ valueAt r a)
  have hu : u ∈ V := v.sep_mem v.transitive (memEval (.inr false) (.inr true) (.inl ())) ρ hs _
    (fun _ _ => realize_memEval v.transitive _ _ _ _)
  refine ⟨u,hu,fun A ha => ?_⟩
  change subsetCode (vertex κ) A ∈ s.sep _ ↔ A ∈ J.filter
  rw [ZFSet.mem_sep,J.mem_filter A ha]
  have ham : subsetCode (vertex κ) A ∈ s := show subsetCode (vertex κ) A ∈ s.toSet from hm.symm ▸ ha
  rw [and_iff_right ham,he ⟨_,ha⟩]
  exact iff_of_eq (congrArg (fun z => kappaSet κ ∈ z) (Elementary.map_val J.emb ha).symm)

end SeedEmbedding
end
end Levy
