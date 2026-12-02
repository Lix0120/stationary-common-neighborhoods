import StationaryPH.Levy.Theorem
import StationaryPH.Collapse.Comparison

namespace Levy.Embedding
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {ν κ : Cardinal.{u}} {M N : Set ZFSet.{u}} (E : Embedding ν κ M N)

/-- The split Q = C × Q′ after the coordinate κ. -/
def tailCut : Cut N ν where
  model := E.target
  infinite := E.infinite
  l := ordinalSet κ
  m := insert (ordinalSet κ) (ordinalSet κ)
  h := E.image
  lm := fun _ h => ZFSet.mem_insert_iff.2 (.inr h)
  mh := fun _ h => (ZFSet.mem_insert_iff.1 h).elim (fun eq => eq ▸ E.moved) (fun h => E.image_trans.subset_of_mem E.moved h)
  trans := E.image_trans
  index_mem := E.cut.index_mem
  middle_mem := E.target.insert_mem E.cut.middle_mem E.cut.middle_mem
  upper_mem := E.cut.upper_mem

abbrev projectCoordinate (p : E.cut.R.Condition) := (E.tailCut.iso (E.cut.iso p).2).1

theorem coordinate_graph : graph E.cut.R.code (E.tailCut.P.code ∘ E.projectCoordinate) ∈ N := by
  have hR := E.image_ground ▸ (E.j ⟨_,E.ground_mem⟩).2
  let x := E.cut.R.code
  have range : ZFSet.range x ∈ N := E.targetR.carrier
  have qTerm : Term N x (fun p => E.cut.Q.code (E.cut.iso p).2) := by
    have h := (Term.app (.param (E.cut.iso_graph_mem hR)) (Term.input (W := N) (v := x))).second
    simpa only [x,valueAt_graph E.cut.R.code_injective,Function.comp_apply,prodCode,secondCoord_pair] using h
  have hQ := (E.cut.factors_mem hR).2
  have qGraph := E.tailCut.iso_graph_mem hQ
  have t := (Term.app (.param qGraph) qTerm).first
  have eval (p : E.cut.R.Condition) :
      valueAt (graph E.tailCut.R.code (prodCode E.tailCut.P.code E.tailCut.Q.code ∘ E.tailCut.iso)) (E.cut.Q.code (E.cut.iso p).2) =
        prodCode E.tailCut.P.code E.tailCut.Q.code (E.tailCut.iso (E.cut.iso p).2) :=
    valueAt_graph E.tailCut.R.code_injective _
  have term : Term N x (E.tailCut.P.code ∘ E.projectCoordinate) := by
    simpa only [eval,prodCode,firstCoord_pair,Function.comp_apply,projectCoordinate] using t
  exact E.target.termImage_mem range (.pair .input term)

/-- The filter on the κ-coordinate, obtained by projection of K, is in N[K]. -/
theorem coordinate_filter_mem {K : Set E.cut.R.Condition} (gen : GenericOver N E.cut.R.code K) :
    subsetCode E.tailCut.P.code (E.projectCoordinate '' K) ∈ extension N E.cut.R.code K := by
  have top := gen.top_mem E.targetR
  let W := E.targetR.extension_zfc E.target E.cut.R.code_injective gen
  have sub := ground_subset_extension E.target (E.targetR.conditions ⊤) top
  have ks : subsetCode E.cut.R.code K ∈ extension N E.cut.R.code K :=
    ⟨genericTags.toName E.cut.R.code,E.target.genericCode_mem _ (E.targetR.conditions ⊤) E.targetR.carrier,val_generic _ _ top⟩
  let a (p : K) := E.cut.R.code p.1
  have im := W.separationReplacement.image_mem (show ZFSet.range a ∈ _ from ks) (.app (.param (sub E.coordinate_graph)) .input)
  have eq : ZFSet.range (fun i : K => valueAt (graph E.cut.R.code (E.tailCut.P.code ∘ E.projectCoordinate)) (a i)) =
      subsetCode E.tailCut.P.code (E.projectCoordinate '' K) := by
    ext z; rw [ZFSet.mem_range,mem_subsetCode]
    simp only [a,valueAt_graph E.cut.R.code_injective,Function.comp_apply,mem_image]
    exact ⟨fun ⟨i,he⟩ => ⟨_,⟨i.1,i.2,rfl⟩,he⟩,fun ⟨_,⟨i,hi,rfl⟩,he⟩ => ⟨⟨i,hi⟩,he⟩⟩
  exact eq ▸ im

abbrev Fn (ν κ : Cardinal.{u}) := Collapse.Condition ν κ.ord.toType

def coordinateCode (p : Fn ν κ) := ZFSet.range fun i : p.dom =>
  tag (ordinalSet κ) (ordinalValue i.1) (ordinalValue (p.value i))

theorem entry_iff (p : Fn ν κ) (i : ν.ord.toType) (x : κ.ord.toType) :
    tag (ordinalSet κ) (ordinalValue i) (ordinalValue x) ∈ coordinateCode p ↔ ∃ h : i ∈ p.dom, p.value ⟨i,h⟩ = x := by
  rw [coordinateCode,ZFSet.mem_range]
  constructor
  · rintro ⟨a,he⟩
    obtain ⟨hk,hv⟩ := ZFSet.pair_inj.1 he
    obtain rfl := ordinalValue_injective (ZFSet.pair_inj.1 hk).2
    exact ⟨a.2,ordinalValue_injective hv⟩
  · rintro ⟨h,rfl⟩; exact ⟨⟨_,h⟩,rfl⟩

theorem coordinateCode_subset (p q : Fn ν κ) : coordinateCode q ⊆ coordinateCode p ↔ p ≤ q := by
  constructor
  · intro h
    have atPoint (i : q.dom) := (entry_iff p i.1 (q.value i)).1 (h ((entry_iff q i.1 _).2 ⟨i.2,rfl⟩))
    exact ⟨fun i hi => (atPoint ⟨i,hi⟩).choose,fun i => (atPoint i).choose_spec⟩
  · rintro ⟨ds,val⟩ z hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hz
    exact (entry_iff p i.1 _).2 ⟨ds i.2,val i⟩

theorem coordinateCode_valid (p : Fn ν κ) : Valid ν (ordinalSet κ) (insert (ordinalSet κ) (ordinalSet κ)) (coordinateCode p) := by
  refine ⟨(card_range_le _).trans_lt p.small,?_,?_⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hz
    exact ⟨_,ZFSet.mem_insert _ _,ZFSet.mem_irrefl _,_,ZFSet.mem_range.2 ⟨_,rfl⟩,_,ZFSet.mem_range.2 ⟨_,rfl⟩,rfl⟩
  · rintro k x y hx hy
    obtain ⟨i,he⟩ := ZFSet.mem_range.1 hx
    obtain ⟨j,he'⟩ := ZFSet.mem_range.1 hy
    have key := (ZFSet.pair_inj.1 he).1.trans (ZFSet.pair_inj.1 he').1.symm
    obtain rfl : i = j := Subtype.ext (ordinalValue_injective (ZFSet.pair_inj.1 key).2)
    exact (ZFSet.pair_inj.1 he).2.symm.trans (ZFSet.pair_inj.1 he').2

private theorem coordinate_shape {p : ZFSet.{u}} (h : Valid ν (ordinalSet κ) (insert (ordinalSet κ) (ordinalSet κ)) p) {z : ZFSet.{u}} (hz : z ∈ p) :
    ∃ i : ν.ord.toType, ∃ x : κ.ord.toType, z = tag (ordinalSet κ) (ordinalValue i) (ordinalValue x) := by
  obtain ⟨a,ha,hn,i,hi,x,hx,rfl⟩ := h.entry z hz
  obtain rfl := (ZFSet.mem_insert_iff.1 ha).resolve_right hn
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hi
  obtain ⟨x,rfl⟩ := ZFSet.mem_range.1 hx
  exact ⟨i,x,rfl⟩

theorem coordinate_decode {p : ZFSet.{u}} (h : Valid ν (ordinalSet κ) (insert (ordinalSet κ) (ordinalSet κ)) p) :
    ∃ q : Fn ν κ, coordinateCode q = p := by
  let S := {i : ν.ord.toType | ∃ x : κ.ord.toType, tag (ordinalSet κ) (ordinalValue i) (ordinalValue x) ∈ p}
  let f (i : S) := i.2.choose
  let entry (i : S) : p.toSet := ⟨_,i.2.choose_spec⟩
  have inj : Function.Injective entry := by
    intro i j he
    exact Subtype.ext (ordinalValue_injective (ZFSet.pair_inj.1 (ZFSet.pair_inj.1 (congrArg Subtype.val he)).1).2)
  let q : Fn ν κ := ⟨S,(mk_le_of_injective ((equivShrink _).injective.comp inj)).trans_lt h.small,f⟩
  refine ⟨q,ZFSet.ext fun z => ?_⟩
  constructor
  · intro hz; obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hz; exact i.2.choose_spec
  · intro hz
    obtain ⟨i,x,rfl⟩ := coordinate_shape h hz
    let k : S := ⟨i,x,hz⟩
    have val := h.functional _ _ _ k.2.choose_spec hz
    exact ZFSet.mem_range.2 ⟨k,congrArg (ZFSet.pair (ZFSet.pair (ordinalSet κ) (ordinalValue i))) val⟩

/-- The first factor of Q is the entire partial-function collapse when N is closed under <ν sequences. -/
def coordinateIso (cl : ClosedSequences N ν) : Fn ν κ ≃o E.tailCut.P.Condition := by
  have mem (p : Fn ν κ) : coordinateCode p ∈ N := by
    let I := p.dom
    let e : (#I).ord.toType ≃ I := Classical.choice (Cardinal.eq.mp (Cardinal.mk_ord_toType (#I)))
    let f (i : (#I).ord.toType) := tag (ordinalSet κ) (ordinalValue (e i).1) (ordinalValue (p.value (e i)))
    have H := E.target.graphRange_mem (cl _ (ord_lt_ord.2 p.small) f (fun i =>
      E.target.pairCode_mem (E.target.pairCode_mem E.cut.middle_mem (E.target.transitive E.cut.index_mem (ZFSet.mem_range.2 ⟨_,rfl⟩)))
        (E.target.transitive E.cut.middle_mem (ZFSet.mem_range.2 ⟨_,rfl⟩))))
    rw [graphRange_graph] at H
    have eq : ZFSet.range f = coordinateCode p := by
      ext z; rw [coordinateCode,ZFSet.mem_range,ZFSet.mem_range]
      exact ⟨fun ⟨i,h⟩ => ⟨e i,h⟩,fun ⟨i,h⟩ => ⟨e.symm i,by simpa [f] using h⟩⟩
    exact eq ▸ H
  let g (p : Fn ν κ) := E.tailCut.P.ofMem _ (mem_carrier.2 ⟨mem p,coordinateCode_valid p⟩)
  have map (p q : Fn ν κ) : g p ≤ g q ↔ p ≤ q := by
    change E.tailCut.P.code (g q) ⊆ E.tailCut.P.code (g p) ↔ _
    simp only [g,Poset.code_ofMem,coordinateCode_subset]
  have sur : Function.Surjective g := by
    intro q
    obtain ⟨p,eq⟩ := coordinate_decode (mem_carrier.1 (E.tailCut.P.code_mem q)).2
    exact ⟨p,E.tailCut.P.code_injective ((E.tailCut.P.code_ofMem _ _).trans eq)⟩
  exact { toEquiv := Equiv.ofBijective g ⟨(OrderEmbedding.ofMapLEIff g map).injective,sur⟩
          map_rel_iff' := map _ _ }

theorem coordinateIso_code (cl : ClosedSequences N ν) (p : Fn ν κ) :
    E.tailCut.P.code (E.coordinateIso cl p) = coordinateCode p := E.tailCut.P.code_ofMem _ _

end
end Levy.Embedding
