import StationaryPH.Forcing.SetOperations

namespace Extraction.InternalSets
open Set Forcing
universe u
variable {W : Set ZFSet.{u}} {I : Type u} {v : I → ZFSet.{u}}

/-- A material graph gives a term on its domain. -/
theorem Term.of_graph (hv : Function.Injective v) {f : I → ZFSet.{u}} (h : graph v f ∈ W) : Term W v f := by
  simpa only [valueAt_graph hv] using (Term.app (Term.param h) (Term.input (v := v)))

open Classical in
theorem Term.ite_mem (W₀ : SeparationReplacement W) (hv : Function.Injective v) (dom : ZFSet.range v ∈ W)
    {a b f g : I → ZFSet.{u}} (ta : Term W v a) (tb : Term W v b) (tf : Term W v f) (tg : Term W v g) :
    Term W v (fun i => if a i ∈ b i then f i else g i) := by
  let S := {i | a i ∈ b i}
  have yes : subsetCode v S ∈ W := W₀.sep_mem dom ta tb
  have no : subsetCode v Sᶜ ∈ W := by
    convert W₀.diff_mem dom yes using 1
    apply ZFSet.ext
    intro z
    rw [mem_subsetCode,ZFSet.mem_diff,ZFSet.mem_range,mem_subsetCode]
    exact ⟨fun ⟨i,hi,e⟩ => ⟨⟨i,e⟩,fun ⟨j,hj,h⟩ => hi (hv (h.trans e.symm) ▸ hj)⟩,
      fun ⟨⟨i,e⟩,h⟩ => ⟨i,fun hi => h ⟨i,hi,e⟩,e⟩⟩
  have h₁ := W₀.image_mem yes ((Term.input.pair tf).subst (Subtype.val : S → I) .input)
  have h₂ := W₀.image_mem no ((Term.input.pair tg).subst (Subtype.val : (Sᶜ : Set I) → I) .input)
  apply Term.of_graph hv
  convert union_mem_model W₀ h₁ h₂ using 1
  apply ZFSet.ext
  intro z
  rw [graph,ZFSet.mem_range,ZFSet.mem_union,ZFSet.mem_range,ZFSet.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    by_cases h : a i ∈ b i
    · exact Or.inl ⟨⟨i,h⟩,by simp only [if_pos h]⟩
    · exact Or.inr ⟨⟨i,h⟩,by simp only [if_neg h]⟩
  · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨i,by simp only [if_pos (show a i ∈ b i from i.2)]⟩
    · exact ⟨i,by simp only [if_neg (show a i ∉ b i from i.2)]⟩

end Extraction.InternalSets
