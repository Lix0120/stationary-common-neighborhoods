import StationaryPH.Iteration.CollapseCoordinate
import StationaryPH.Levy.Ground

namespace Levy.Embedding
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
private abbrev P := groundPoset μ κ hμ
private abbrev K (κ : Cardinal.{u}) := κ.ord.toType
private abbrev ord {K : Type u} [LinearOrder K] [WellFoundedLT K] (x : K) := ordinalValue x
def entry (x : K μ × K κ) := tag (ordinalSet κ) (ord x.1) (ord x.2)
private def slice (s : (P (κ := κ) hμ).Condition) (a : K κ) := subsetCode (entry (μ := μ)) {x : K μ × K κ |
  tag (ord a) (ord x.1) (ord x.2) ∈ (P hμ).code s}

private theorem entry_inj : Function.Injective (entry (μ := μ) (κ := κ)) := by
  intro x y h; apply Prod.ext
  · exact ordinalValue_injective (ZFSet.pair_inj.1 (ZFSet.pair_inj.1 h).1).2
  · exact ordinalValue_injective (ZFSet.pair_inj.1 h).2

private theorem slice_valid (s : (P (κ := κ) hμ).Condition) (a : K κ) :
    Valid μ (ordinalSet κ) (insert (ordinalSet κ) (ordinalSet κ)) (slice hμ s a) := by
  let S := {x : K μ × K κ | tag (ord a) (ord x.1) (ord x.2) ∈ (P hμ).code s}
  let b (i : S) := (equivShrink ((P hμ).code s).toSet) ⟨_,i.2⟩
  have hi : Function.Injective b := by
    intro i j he
    have h := congrArg Subtype.val ((equivShrink ((P hμ).code s).toSet).injective he)
    apply Subtype.ext
    exact Prod.ext (ordinalValue_injective (ZFSet.pair_inj.1 (ZFSet.pair_inj.1 h).1).2) (ordinalValue_injective (ZFSet.pair_inj.1 h).2)
  refine ⟨(card_range_le (fun i : S => entry i.1)).trans_lt ((mk_le_of_injective hi).trans_lt (ground_valid s).small),?_,?_⟩
  · intro z hz; obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_subsetCode.1 hz
    exact ⟨_,ZFSet.mem_insert _ _,ZFSet.mem_irrefl _,_,ZFSet.mem_range.2 ⟨i,rfl⟩,_,ZFSet.mem_range.2 ⟨b,rfl⟩,rfl⟩
  · intro k x y hx hy
    obtain ⟨⟨i,b⟩,hi,he⟩ := mem_subsetCode.1 hx; obtain ⟨⟨j,c⟩,hj,he'⟩ := mem_subsetCode.1 hy
    obtain ⟨hk,hb⟩ := ZFSet.pair_inj.1 he; obtain ⟨hk',hc⟩ := ZFSet.pair_inj.1 he'
    have ij : i = j := ordinalValue_injective (ZFSet.pair_inj.1 (hk.trans hk'.symm)).2; subst j
    exact hb.symm.trans (((ground_valid s).functional _ _ _ hi hj).trans hc)

/-- Every partial map of size <μ into κ occurs on a single coordinate below κ. -/
private theorem slice_onto (hr : κ.IsRegular) (hlt : μ < κ) (f : Fn μ κ) :
    ∃ (s : (P (κ := κ) hμ).Condition) (a : K κ), slice hμ s a = coordinateCode f := by
  obtain ⟨n,hn⟩ := ZFSet.mem_range.1 (show ordinalSet μ ∈ ordinalSet κ from
    mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal μ) ((size_ordinalSet μ).trans_lt hlt))
  obtain ⟨b,hb⟩ := Extraction.exists_strict_bound hr ((mk_range_le (f := f.value)).trans_lt (f.small.trans hlt))
  let α := max n b
  let r := ZFSet.range (fun x : f.dom => tag (ord α) (ord x.1) (ord (f.value x)))
  have valid : Valid μ (ordinalSet μ) (ordinalSet κ) r := by
    refine ⟨(card_range_le _).trans_lt f.small,?_,?_⟩
    · intro z hz; obtain ⟨x,rfl⟩ := ZFSet.mem_range.1 hz
      exact ⟨_,ZFSet.mem_range.2 ⟨α,rfl⟩,fun h => (not_lt_of_ge (le_max_left n b)) (ordinalValue_mem.1 (hn.symm ▸ h)),_,ZFSet.mem_range.2 ⟨_,rfl⟩,
        _,ordinalValue_mem.2 ((hb (f.value x) ⟨x,rfl⟩).trans_le (le_max_right n b)),rfl⟩
    · rintro k x y hx hy
      obtain ⟨i,he⟩ := ZFSet.mem_range.1 hx; obtain ⟨j,he'⟩ := ZFSet.mem_range.1 hy
      obtain rfl : i = j := Subtype.ext (ordinalValue_injective (ZFSet.pair_inj.1 ((ZFSet.pair_inj.1 he).1.trans (ZFSet.pair_inj.1 he').1.symm)).2)
      exact (ZFSet.pair_inj.1 he).2.symm.trans (ZFSet.pair_inj.1 he').2
  let p := (P (κ := κ) hμ).ofMem r (mem_carrier.2 ⟨Set.mem_univ _,valid⟩)
  refine ⟨p,α,ZFSet.ext fun z => ?_⟩
  rw [slice,mem_subsetCode,coordinateCode,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨i,x⟩,hi,rfl⟩
    change tag (ord α) (ord i) (ord x) ∈ (P hμ).code p at hi
    rw [Poset.code_ofMem] at hi; obtain ⟨j,he⟩ := ZFSet.mem_range.1 hi
    obtain ⟨hk,hv⟩ := ZFSet.pair_inj.1 he
    exact ⟨j,congrArg₂ (fun i x => tag (ordinalSet κ) i x) (ZFSet.pair_inj.1 hk).2 hv⟩
  · rintro ⟨i,rfl⟩; refine ⟨(i.1,f.value i),?_,rfl⟩
    change tag (ord α) (ord i.1) (ord (f.value i)) ∈ (P hμ).code p
    rw [Poset.code_ofMem]; exact ZFSet.mem_range.2 ⟨i,rfl⟩

include hμ in
/-- C is in a transitive model containing the original collapse, μ and κ. -/
theorem coordinateCarrier_mem {M : Set ZFSet.{u}} (W : ZFCMinus M) (hr : κ.IsRegular) (hlt : μ < κ)
    (ι : ordinalSet μ ∈ M) (k : ordinalSet κ ∈ M) (ground : Embedding.ground (ν := μ) (κ := κ) ∈ M) :
    ZFSet.range (coordinateCode (ν := μ) (κ := κ)) ∈ M := by
  let Q := P (κ := κ) hμ
  let w := prodCode Q.code (ord (K := K κ))
  let v := entry (μ := μ) (κ := κ)
  have src : ZFSet.range w ∈ M := by rw [range_prodCode,Q.range_code]; exact W.prod_mem ground k
  let x := prodCode (ord (K := K μ)) (ord (K := K κ))
  have triples : ZFSet.range x ∈ M := by rw [range_prodCode]; exact W.prod_mem ι k
  have tv := Term.pair ((Term.param (v := x) k).pair Term.input.first) Term.input.second
  have vs : ZFSet.range v ∈ M := W.termImage_mem triples (by simpa only [x,prodCode,v,entry,tag,firstCoord_pair,secondCoord_pair] using tv)
  let F := prodCode w v
  have fs : ZFSet.range F ∈ M := by rw [range_prodCode]; exact W.prod_mem src vs
  let t := Term.input (W := M) (v := F)
  have inc := W.separationReplacement.sep_mem fs ((t.first.second.pair t.second.first.second).pair t.second.second) t.first.first
  let R := subsetCode F {z | tag (ord z.1.2) (ord z.2.1) (ord z.2.2) ∈ Q.code z.1.1}
  have inM : R ∈ M := by simpa only [F,w,v,entry,tag,prodCode,firstCoord_pair,secondCoord_pair] using inc
  have hw : Function.Injective w := prodCode_injective Q.code_injective ordinalValue_injective
  have row (i : Q.Condition × K κ) : sectionAt R (w i) = slice hμ i.1 i.2 := by
    apply ZFSet.ext; intro z; rw [mem_sectionAt,mem_subsetCode,slice,mem_subsetCode]
    constructor
    · rintro ⟨⟨j,a⟩,h,he⟩; obtain ⟨h₁,h₂⟩ := ZFSet.pair_inj.1 he; obtain rfl := hw h₁; exact ⟨a,h,h₂⟩
    · rintro ⟨a,h,rfl⟩; exact ⟨(i,a),h,rfl⟩
  have im := W.termImage_mem src (Term.fiber (.param inM) .input)
  have eq : ZFSet.range (fun i => sectionAt R (w i)) = ZFSet.range (coordinateCode (ν := μ) (κ := κ)) := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_range,ZFSet.mem_range]
    constructor
    · rintro ⟨i,rfl⟩; obtain ⟨p,hp⟩ := coordinate_decode (slice_valid hμ i.1 i.2); exact ⟨p,hp.trans (row i).symm⟩
    · rintro ⟨f,rfl⟩; obtain ⟨p,a,he⟩ := slice_onto hμ hr hlt f; exact ⟨(p,a),(row _).trans he⟩
  exact eq ▸ im

end
end Levy.Embedding
