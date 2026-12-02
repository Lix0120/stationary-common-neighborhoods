import StationaryPH.Forcing.Seed

namespace Forcing
open Set Extraction.InternalSets
universe u
noncomputable section
variable {W : Set ZFSet.{u}}

private abbrev El (a : ZFSet.{u}) := Shrink.{u} a.toSet
private def el (a : ZFSet.{u}) (i : El a) : ZFSet.{u} := ((equivShrink a.toSet).symm i).val
private theorem el_mem (a : ZFSet.{u}) (i : El a) : el a i ∈ a := ((equivShrink a.toSet).symm i).prop
private theorem exists_el {a z : ZFSet.{u}} (hz : z ∈ a) : ∃ i, el a i = z :=
  ⟨equivShrink a.toSet ⟨z,hz⟩,by simp [el]⟩
private theorem range_el (a : ZFSet.{u}) : ZFSet.range (el a) = a := by
  apply ZFSet.ext; intro z; rw [ZFSet.mem_range]
  exact ⟨fun ⟨i,hi⟩ => hi ▸ el_mem a i,exists_el⟩

theorem union_mem_model (hW : SeparationReplacement W) {a b : ZFSet.{u}} (ha : a ∈ W) (hb : b ∈ W) :
    a ∪ b ∈ W := ZFSet.sUnion_pair ▸ hW.sUnion_mem (hW.pair_mem ha hb)

theorem inter_mem_model (hW : SeparationReplacement W) {a b : ZFSet.{u}} (ha : a ∈ W) (hb : b ∈ W) :
    a ∩ b ∈ W := by
  have he : a ∩ b = a \ (a \ b) := by apply ZFSet.ext; intro z; simp only [ZFSet.mem_inter,ZFSet.mem_diff]; tauto
  exact he.symm ▸ hW.diff_mem ha (hW.diff_mem ha hb)

theorem valueAt_mem_model (hW : SeparationReplacement W) {a b : ZFSet.{u}} (ha : a ∈ W) (hb : b ∈ W) :
    valueAt a b ∈ W := by
  have hi := hW.image_mem (show ZFSet.range (fun _ : PUnit.{u+1} => b) ∈ W from by
    have he : ZFSet.range (fun _ : PUnit.{u+1} => b) = ({b,b} : ZFSet) := by apply ZFSet.ext; simp [ZFSet.mem_range,eq_comm]
    exact he.symm ▸ hW.pair_mem hb hb) (Term.app (.param ha) .input)
  exact hW.transitive hi (ZFSet.mem_range.2 ⟨PUnit.unit,rfl⟩)

theorem unionAlong_mem_model (hW : SeparationReplacement W) {d r : ZFSet.{u}} (hd : d ∈ W) (hr : r ∈ W) :
    unionAlong d r ∈ W := by
  have hi := hW.image_mem ((range_el d).symm ▸ hd) (Term.app (.param hr) .input)
  have he : ZFSet.range (fun x : d.toSet => valueAt r x) = ZFSet.range (fun i : El d => valueAt r (el d i)) := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_range,ZFSet.mem_range]
    exact ⟨fun ⟨x,h⟩ => ⟨equivShrink d.toSet x,by simpa [el] using h⟩,
      fun ⟨i,h⟩ => ⟨(equivShrink d.toSet).symm i,h⟩⟩
  exact hW.sUnion_mem (he.symm ▸ hi)

theorem preimageAlong_mem_model (hW : SeparationReplacement W) {d r a : ZFSet.{u}}
    (hd : d ∈ W) (hr : r ∈ W) (ha : a ∈ W) : preimageAlong d r a ∈ W := by
  have hi := hW.sep_mem ((range_el d).symm ▸ hd) (Term.app (.param hr) .input) (.param ha)
  have he : preimageAlong d r a = subsetCode (el d) {i | valueAt r (el d i) ∈ a} := by
    apply ZFSet.ext; intro z
    rw [mem_preimageAlong,mem_subsetCode]; constructor
    · rintro ⟨hz,hv⟩; obtain ⟨i,rfl⟩ := exists_el hz; exact ⟨i,hv,rfl⟩
    · rintro ⟨i,hi,rfl⟩; exact ⟨el_mem d i,hi⟩
  exact he.symm ▸ hi

theorem diagonalAlong_mem_model (hW : SeparationReplacement W) {d r : ZFSet.{u}}
    (hd : d ∈ W) (hr : r ∈ W) : diagonalAlong d r ∈ W := by
  let v := prodCode (el (ZFSet.sUnion d)) (el d)
  have hbase : ZFSet.range v ∈ W := by
    rw [show ZFSet.range v = _ from range_prodCode _ _,range_el,range_el]
    exact hW.prod_mem (hW.sUnion_mem hd) hd
  have hfst : Function.Injective (el (ZFSet.sUnion d)) := Subtype.val_injective.comp (equivShrink _).symm.injective
  have hsnd : Function.Injective (el d) := Subtype.val_injective.comp (equivShrink _).symm.injective
  let A := {i | firstCoord (v i) ∈ secondCoord (v i)}
  let B := {i | secondCoord (v i) ∈ valueAt r (firstCoord (v i))}
  have ha : subsetCode v A ∈ W := hW.sep_mem hbase (.first .input) (.second .input)
  have hb : subsetCode v B ∈ W := hW.sep_mem hbase (.second .input) (.app (.param hr) (.first .input))
  have hab : subsetCode v (A ∩ B) ∈ W :=
    (subsetCode_inter (prodCode_injective hfst hsnd) A B).symm ▸ inter_mem_model hW ha hb
  let T := A ∩ B
  have hi := hW.image_mem (show ZFSet.range (fun i : T => v i) ∈ W from hab) (.second .input)
  have he : diagonalAlong d r = ZFSet.range (fun i : T => secondCoord (v i)) := by
    apply ZFSet.ext; intro z
    rw [mem_diagonalAlong,ZFSet.mem_range]
    constructor
    · rintro ⟨hz,x,hx,hv⟩
      obtain ⟨j,rfl⟩ := exists_el hz
      obtain ⟨i,rfl⟩ := exists_el (ZFSet.mem_sUnion_of_mem hx hz)
      refine ⟨⟨(i,j),?_,?_⟩,?_⟩
      · simpa [A,v,prodCode] using hx
      · simpa [B,v,prodCode] using hv
      · simp [v,prodCode]
    · rintro ⟨⟨⟨i,j⟩,hA,hB⟩,rfl⟩
      simp only [v,prodCode,secondCoord_pair]
      exact ⟨el_mem _ _,el _ i,by simpa [A,v,prodCode] using hA,by simpa [B,v,prodCode] using hB⟩
  exact he.symm ▸ hi

end
end Forcing
