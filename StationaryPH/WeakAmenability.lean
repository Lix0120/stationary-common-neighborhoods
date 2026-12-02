import StationaryPH.NormalUltrapower
import StationaryPH.Forcing.SetOperations

namespace Extraction.InternalSets.NormalMUltrafilter
open Set Filter
universe u
variable {K : Type u} [LinearOrder K] {M : Set ZFSet.{u}} {v : K → ZFSet.{u}}

/-- U ∩ a ∈ M whenever a has cardinality κ in M. The internal bijection from κ to a
is represented by its graph, with a as its range. -/
def WeaklyAmenable (U : NormalMUltrafilter M v) : Prop :=
  ∀ f : InternalFunction M v, Function.Injective f.1 →
    (ZFSet.range f.1).sep (fun z => ∃ S ∈ U.filter, subsetCode v S = z) ∈ M

end Extraction.InternalSets.NormalMUltrafilter

namespace Forcing.SetFormula
open Set Filter Extraction.InternalSets
universe u
noncomputable section
variable {K : Type u} [LinearOrder K] [WellFoundedLT K] {M : Set ZFSet.{u}}
variable (ops : SeparationReplacement M) (hK : ZFSet.range (ordinalValue (K := K)) ∈ M)
    {U : NormalMUltrafilter M (ordinalValue (K := K))} (N : TransitiveUltrapower U)

include ops hK in
private theorem sections_graph (r : K → Set K)
    (hrel : subsetCode (prodCode (ordinalValue (K := K)) ordinalValue) {p | p.2 ∈ r p.1} ∈ M) :
    graph (ordinalValue (K := K)) (fun i => subsetCode (ordinalValue (K := K)) (r i)) ∈ M := by
  let R := subsetCode (prodCode (ordinalValue (K := K)) ordinalValue) {p | p.2 ∈ r p.1}
  have hr (i : K) : sectionAt R (ordinalValue i) = subsetCode (ordinalValue (K := K)) (r i) := by
    apply ZFSet.ext
    intro z
    simp only [R,mem_sectionAt,mem_subsetCode,Prod.exists,prodCode,mem_setOf_eq,ZFSet.pair_inj]
    exact ⟨fun ⟨a,b,h,ha,hb⟩ => ⟨b,ordinalValue_injective ha ▸ h,hb⟩,
      fun ⟨b,h,hb⟩ => ⟨i,b,h,rfl,hb⟩⟩
  have hRel : R ∈ M := hrel
  have h := ops.image_mem hK (Term.pair .input (Term.fiber (.param hRel) .input))
  simpa only [hr] using h

private def row (f : InternalFunction M (ordinalValue (K := K))) (i : K) : Set K :=
  {x | x = i ∨ i < x ∧ ordinalValue i ∈ f.1 x}

include ops hK in
private theorem row_graph (f : InternalFunction M (ordinalValue (K := K))) : graph (ordinalValue (K := K)) (fun i => subsetCode (ordinalValue (K := K)) (row f i)) ∈ M := by
  let d := prodCode (ordinalValue (K := K)) (ordinalValue (K := K))
  have hd : ZFSet.range d ∈ M := by rw [show d = _ from rfl,range_prodCode]; exact ops.prod_mem hK hK
  have hL : Term M d (fun p => ordinalValue p.1) := by simpa only [d,prodCode,firstCoord_pair] using (Term.input (v := d) (W := M)).first
  have hR : Term M d (fun p => ordinalValue p.2) := by simpa only [d,prodCode,secondCoord_pair] using (Term.input (v := d) (W := M)).second
  have heq : subsetCode d {p | p.2 = p.1} ∈ M := by
    simpa only [ordinalValue_injective.eq_iff] using ops.sep_eq hd hR hL
  have hlt : subsetCode d {p | p.1 < p.2} ∈ M := by
    simpa only [ordinalValue_mem] using ops.sep_mem hd hL hR
  have hf := ops.sep_mem hd hL ((f.term ordinalValue_injective).subst Prod.snd hR)
  let R := subsetCode d {p | p.2 ∈ row f p.1}
  have hrel : R ∈ M := by
    have he : R = subsetCode d {p | p.2 = p.1} ∪
        (subsetCode d {p | p.1 < p.2} ∩ subsetCode d {p | ordinalValue p.1 ∈ f.1 p.2}) := by
      rw [← subsetCode_inter (prodCode_injective ordinalValue_injective ordinalValue_injective),← subsetCode_union]
      rfl
    exact he ▸ union_mem_model ops heq (inter_mem_model ops hlt hf)
  exact sections_graph ops hK _ hrel

private theorem row_injective (f : InternalFunction M (ordinalValue (K := K))) :
    Function.Injective (fun i => subsetCode (ordinalValue (K := K)) (row f i)) := by
  intro i j hij
  have h (a b : K) (he : subsetCode (ordinalValue (K := K)) (row f a) = subsetCode (ordinalValue (K := K)) (row f b)) : b ≤ a := by
    have ha : ordinalValue a ∈ subsetCode (ordinalValue (K := K)) (row f a) := (val_mem_subsetCode ordinalValue_injective).2 (Or.inl rfl)
    rcases (val_mem_subsetCode ordinalValue_injective).1 (he ▸ ha) with h | ⟨h,_⟩
    exacts [h.ge,h.le]
  exact le_antisymm (h j i hij.symm) (h i j hij)

private theorem row_large (f : InternalFunction M (ordinalValue (K := K))) (i : K) :
    row f i ∈ U.filter ↔ {x | ordinalValue i ∈ f.1 x} ∈ U.filter := by
  change (∀ᶠ x in U.filter, x ∈ row f i) ↔ ∀ᶠ x in U.filter, ordinalValue i ∈ f.1 x
  have ht := U.tails i
  refine ⟨fun hr => (hr.and ht).mono (fun x hx => ?_),fun h => (h.and ht).mono fun _ h' => Or.inr ⟨h'.2,h'.1⟩⟩
  rcases hx.1 with h | h
  · exact (lt_irrefl i (h ▸ hx.2)).elim
  · exact h.2

include ops hK in
private theorem measure_indices (hU : U.WeaklyAmenable) (f : InternalFunction M (ordinalValue (K := K))) :
    subsetCode (ordinalValue (K := K)) {i | {x | ordinalValue i ∈ f.1 x} ∈ U.filter} ∈ M := by
  let g : InternalFunction M (ordinalValue (K := K)) := ⟨_,row_graph ops hK f⟩
  let D := (ZFSet.range g.1).sep (fun z => ∃ S ∈ U.filter, subsetCode (ordinalValue (K := K)) S = z)
  have hd : D ∈ M := hU g (row_injective f)
  have hv (i : K) : g.1 i ∈ D ↔ {x | ordinalValue i ∈ f.1 x} ∈ U.filter := by
    rw [show D = _ from rfl,ZFSet.mem_sep, and_iff_right (ZFSet.mem_range.2 ⟨i,rfl⟩),← row_large (U := U) f]
    constructor
    · rintro ⟨S,hS,he⟩
      have eqS : S = row f i := by
        ext x
        exact (val_mem_subsetCode ordinalValue_injective).symm.trans
          ((congrArg (ordinalValue x ∈ ·) he).to_iff.trans (val_mem_subsetCode ordinalValue_injective))
      exact eqS ▸ hS
    · intro h; exact ⟨_,h,rfl⟩
  simpa only [hv] using ops.sep_mem hK (g.term ordinalValue_injective) (.param hd)

include ops hK in
private theorem inter_target {a b : ZFSet.{u}} (ha : a ∈ target N) (hb : b ∈ target N) : a ∩ b ∈ target N := by
  obtain ⟨f,rfl⟩ := ha
  obtain ⟨g,rfl⟩ := hb
  let H : InternalFunction M (ordinalValue (K := K)) := .ofTerm ops hK ((f.term ordinalValue_injective).diff
    ((f.term ordinalValue_injective).diff (g.term ordinalValue_injective)))
  have mem (k : InternalFunction M (ordinalValue (K := K))) : N.val k ∈ N.val H ↔ N.val k ∈ N.val f ∧ N.val k ∈ N.val g := by
    rw [N.mem_iff,N.mem_iff,N.mem_iff]
    have eqv (x : K) : k.1 x ∈ H.1 x ↔ k.1 x ∈ f.1 x ∧ k.1 x ∈ g.1 x := by
      change _ ∈ _ \ (_ \ _) ↔ _
      simp only [ZFSet.mem_diff]; tauto
    simpa only [eqv] using (eventually_and : _)
  refine ⟨H,?_⟩
  apply ZFSet.ext; intro z
  rw [ZFSet.mem_inter]
  constructor
  · intro h; obtain ⟨k,rfl⟩ := N.transitive h; exact (mem k).1 h
  · intro h; obtain ⟨k,rfl⟩ := N.transitive h.1; exact (mem k).2 h

include ops hK in
/-- Weak amenability of the normal M-ultrafilter implies κ-powerset preservation of its ultrapower. -/
theorem sameSubsets_of_weaklyAmenable (hU : U.WeaklyAmenable) : SameSubsets (ordinalValue (K := K)) M (target N) := by
  letI := U.proper
  intro S
  constructor
  · intro hS
    let f := TransitiveUltrapower.const ops hK _ hS
    let d := TransitiveUltrapower.identity ops hK
    have hd := N.identity_eq ops hK
    have ha : N.val d ∩ N.val f = subsetCode (ordinalValue (K := K)) S := by
      apply ZFSet.ext; intro z
      rw [ZFSet.mem_inter,hd,mem_subsetCode,mem_subsetCode]
      have inside (i : K) : ordinalValue i ∈ N.val f ↔ i ∈ S := by
        rw [← N.fixed ops hK i,TransitiveUltrapower.j,N.mem_iff]
        change (∀ᶠ _ in U.filter, ordinalValue i ∈ subsetCode (ordinalValue (K := K)) S) ↔ i ∈ S
        rw [eventually_const,val_mem_subsetCode ordinalValue_injective]
      exact ⟨fun ⟨⟨i,_,he⟩,h⟩ => ⟨i,(inside i).1 (he ▸ h),he⟩,
        fun ⟨i,h,he⟩ => ⟨⟨i,trivial,he⟩,he ▸ (inside i).2 h⟩⟩
    exact ha ▸ inter_target ops hK N ⟨d,rfl⟩ ⟨f,rfl⟩
  · rintro ⟨f,hf⟩
    have eqS : S = {i | {x | ordinalValue i ∈ f.1 x} ∈ U.filter} := by
      ext i
      calc
        i ∈ S ↔ ordinalValue i ∈ N.val f := hf ▸ (val_mem_subsetCode ordinalValue_injective).symm
        _ ↔ N.val (TransitiveUltrapower.const ops hK (ordinalValue i) _) ∈ N.val f :=
          (congrArg (· ∈ N.val f) (N.fixed ops hK i).symm).to_iff
        _ ↔ _ := N.mem_iff _ _
    exact eqS.symm ▸ measure_indices ops hK hU f

include ops hK in
/-- Conversely, agreement on the subsets of κ gives the weak amenability of U. -/
theorem weaklyAmenable_of_sameSubsets (hs : SameSubsets (ordinalValue (K := K)) M (target N)) : U.WeaklyAmenable := by
  intro f _
  let v := ordinalValue (K := K)
  let d := prodCode v v
  have hd : ZFSet.range d ∈ M := by rw [show d = _ from rfl,range_prodCode]; exact ops.prod_mem hK hK
  have hl : Term M d (fun p => v p.1) := by simpa only [d,prodCode,firstCoord_pair] using (Term.input (W := M) (v := d)).first
  have hr : Term M d (fun p => v p.2) := by simpa only [d,prodCode,secondCoord_pair] using (Term.input (W := M) (v := d)).second
  let s (x : K) := {i | v x ∈ f.1 i}
  let g : InternalFunction M v := ⟨fun x => subsetCode v (s x),sections_graph ops hK s
    (ops.sep_mem hd hl ((f.term ordinalValue_injective).subst Prod.snd hr))⟩
  let S := {i : K | {x | v x ∈ f.1 i} ∈ U.filter}
  have hmem (i : K) : v i ∈ N.val g ↔ i ∈ S := by
    rw [show v i = N.val (TransitiveUltrapower.const ops hK (v i) _) from (N.fixed ops hK i).symm,N.mem_iff]
    change (∀ᶠ x in U.filter, v i ∈ subsetCode v (s x)) ↔ _
    exact ⟨fun h => h.mono (fun x hi => (val_mem_subsetCode (v := v) ordinalValue_injective (S := s x) (a := i)).1 hi),
      fun h => Filter.Eventually.mono (p := fun x => v x ∈ f.1 i) h (fun x hi => (val_mem_subsetCode (v := v) ordinalValue_injective (S := s x) (a := i)).2 hi)⟩
  have he : subsetCode v univ ∩ N.val g = subsetCode v S := by
    apply ZFSet.ext; intro z
    rw [ZFSet.mem_inter,mem_subsetCode,mem_subsetCode]
    exact ⟨fun ⟨⟨i,_,hi⟩,hz⟩ => ⟨i,(hmem i).1 (hi ▸ hz),hi⟩,
      fun ⟨i,h,hi⟩ => ⟨⟨i,trivial,hi⟩,hi ▸ (hmem i).2 h⟩⟩
  have hC : subsetCode v univ ∈ target N := ⟨_,N.identity_eq ops hK⟩
  have hS := (hs S).2 (he ▸ inter_target ops hK N hC ⟨g,rfl⟩)
  let A := {i : K | f.1 i ⊆ ZFSet.range v}
  have hA : subsetCode v A ∈ M := by
    have h0 : (∅ : ZFSet.{u}) ∈ M := by
      have eq0 : ZFSet.range v \ ZFSet.range v = ∅ := by apply ZFSet.ext; intro z; simp
      exact eq0 ▸ ops.diff_mem hK hK
    have h := ops.sep_eq hK ((f.term ordinalValue_injective).diff (.param hK)) (.param h0)
    have hz (i : K) : f.1 i \ ZFSet.range v = ∅ ↔ i ∈ A := by
      constructor
      · intro hz z ha; by_contra hn
        have h' := ZFSet.mem_diff.2 ⟨ha,hn⟩
        exact ZFSet.not_mem_empty z (hz ▸ h')
      · intro ha; apply ZFSet.ext; intro z; rw [ZFSet.mem_diff]
        exact ⟨fun ⟨h,hn⟩ => (hn (ha h)).elim,fun h => (ZFSet.not_mem_empty z h).elim⟩
    have hEq : {i | f.1 i \ ZFSet.range v = ∅} = A := Set.ext hz
    exact hEq ▸ h
  let T := A ∩ S
  have hT : subsetCode v T ∈ M := by rw [show T = _ from rfl,subsetCode_inter ordinalValue_injective]; exact inter_mem_model ops hA hS
  have h := ops.image_mem hT ((f.term ordinalValue_injective).subst (Subtype.val : T → K) .input)
  have hf : (ZFSet.range f.1).sep (fun z => ∃ t ∈ U.filter, subsetCode v t = z) = ZFSet.range (fun i : T => f.1 i) := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_sep,ZFSet.mem_range,ZFSet.mem_range]
    constructor
    · rintro ⟨⟨i,rfl⟩,t,ht,he'⟩
      have hsub : f.1 i ⊆ ZFSet.range v := by
        rw [← he']; intro y hy
        obtain ⟨j,_,hj⟩ := mem_subsetCode.1 hy
        exact ZFSet.mem_range.2 ⟨j,hj⟩
      have hj : {x | v x ∈ f.1 i} = t := by ext x; rw [Set.mem_setOf_eq,← he',val_mem_subsetCode ordinalValue_injective]
      exact ⟨⟨i,hsub,show {x | v x ∈ f.1 i} ∈ U.filter from hj.symm ▸ ht⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      refine ⟨⟨i,rfl⟩,{x | v x ∈ f.1 i},i.2.2,?_⟩
      apply ZFSet.ext; intro z; rw [mem_subsetCode]
      constructor
      · rintro ⟨_,h,rfl⟩; exact h
      · intro hz; obtain ⟨j,hj⟩ := ZFSet.mem_range.1 (i.2.1 hz)
        exact ⟨j,show v j ∈ f.1 i from hj.symm ▸ hz,hj⟩
  exact hf.symm ▸ h

include ops hK in
/-- The ultrapower preserves the subsets of κ precisely when its ultrafilter is weakly amenable. -/
theorem weaklyAmenable_iff_sameSubsets : U.WeaklyAmenable ↔ SameSubsets (ordinalValue (K := K)) M (target N) :=
  ⟨sameSubsets_of_weaklyAmenable ops hK N,weaklyAmenable_of_sameSubsets ops hK N⟩

end
end Forcing.SetFormula
