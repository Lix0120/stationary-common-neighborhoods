import StationaryPH.Forcing.ConditionalTerm

namespace Extraction.InternalSets
open Set Forcing
universe u
variable {M : Set ZFSet.{u}} {I J : Type u} {w : I → ZFSet.{u}} {v : J → ZFSet.{u}}

theorem subsetCode_inter_mem (W : SeparationReplacement M) (hw : Function.Injective w)
    {S T : Set I} (hs : subsetCode w S ∈ M) (ht : subsetCode w T ∈ M) : subsetCode w (S ∩ T) ∈ M :=
  (Forcing.subsetCode_inter hw S T).symm ▸ inter_mem_model W hs ht

theorem subsetCode_compl_mem (W : SeparationReplacement M) (hw : Function.Injective w)
    (dom : ZFSet.range w ∈ M) {S : Set I} (hs : subsetCode w S ∈ M) : subsetCode w Sᶜ ∈ M := by
  rw [show Sᶜ = univ \ S from by ext; simp,subsetCode_diff hw,← range_eq_subsetCode]
  exact W.diff_mem dom hs

/-- The fibers of an indexed material family are given by a term on the index set. -/
theorem Term.collect {F : I × J → ZFSet.{u}} (W : SeparationReplacement M) (hw : Function.Injective w)
    {S : Set (I × J)} (hs : subsetCode (prodCode w v) S ∈ M) (t : Term M (prodCode w v) F) :
    Term M w (fun i => subsetCode (fun j => F (i,j)) {j | (i,j) ∈ S}) := by
  let g (a : S) := ZFSet.pair (w a.1.1) (F a.1)
  have fst : Term M (prodCode w v) (fun i => w i.1) := by
    simpa only [prodCode,firstCoord_pair] using (Term.input (W := M) (v := prodCode w v)).first
  have rel : ZFSet.range g ∈ M := W.image_mem hs ((fst.pair t).subst Subtype.val Term.input)
  have eq (i) : sectionAt (ZFSet.range g) (w i) = subsetCode (fun j => F (i,j)) {j | (i,j) ∈ S} := by
    apply ZFSet.ext
    intro z
    rw [mem_sectionAt,ZFSet.mem_range,mem_subsetCode]
    constructor
    · rintro ⟨⟨⟨a,b⟩,h⟩,e⟩
      obtain ⟨hi,he⟩ := ZFSet.pair_inj.1 e
      obtain rfl := hw hi
      exact ⟨b,h,he⟩
    · rintro ⟨b,h,rfl⟩
      exact ⟨⟨(i,b),h⟩,rfl⟩
  simpa only [eq] using ((Term.param rel).fiber (Term.input (v := w)))

theorem Term.collect_univ {F : I × J → ZFSet.{u}} (W : SeparationReplacement M) (hw : Function.Injective w)
    (hi : ZFSet.range w ∈ M) (hj : ZFSet.range v ∈ M) (t : Term M (prodCode w v) F) :
    Term M w (fun i => ZFSet.range (fun j => F (i,j))) := by
  have rect : ZFSet.range (prodCode w v) ∈ M := (range_prodCode w v).symm ▸ W.prod_mem hi hj
  have h := t.collect W hw ((range_eq_subsetCode _ ) ▸ rect)
  simpa only [mem_univ,setOf_true,← range_eq_subsetCode] using h

end Extraction.InternalSets
