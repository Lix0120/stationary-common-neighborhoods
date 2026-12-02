import StationaryPH.Levy.Size
import StationaryPH.Forcing.SequenceClosure

namespace Levy
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {κ : Cardinal.{u}}

theorem small_subset_of_noNewSequences (W : ZFCMinus M) (nn : NoNewSequences M κ)
    {x a : ZFSet.{u}} (ha : a ∈ M) (sub : x ⊆ a) (hs : size x < κ) : x ∈ M := by
  obtain ⟨e⟩ : Nonempty ((size x).ord.toType ≃ Shrink.{u} x.toSet) := Cardinal.eq.1 (mk_ord_toType (size x))
  let f := groundElement x ∘ e
  have h := nn (size x).ord (ord_lt_ord.2 hs) f a ha (fun i => sub ((equivShrink _).symm (e i)).2)
  have hR := W.graphRange_mem h
  rw [graphRange_graph] at hR
  have eq : ZFSet.range f = x := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_range]
    exact ⟨fun ⟨i,hi⟩ => hi ▸ ((equivShrink _).symm (e i)).2,
      fun hz => ⟨e.symm (equivShrink _ ⟨z,hz⟩),by simp [f,groundElement]⟩⟩
  exact eq ▸ hR

end
end Levy
