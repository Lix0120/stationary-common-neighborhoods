import StationaryPH.Levy.Poset
import StationaryPH.Forcing.SequenceClosure

namespace Levy
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section

private theorem mem_union_range {I : Type u} (p : I → ZFSet.{u}) (z : ZFSet.{u}) :
    z ∈ ZFSet.sUnion (ZFSet.range p) ↔ ∃ i, z ∈ p i := by
  rw [ZFSet.mem_sUnion]
  exact ⟨fun ⟨t,ht,hz⟩ => by obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 ht; exact ⟨i,hz⟩,
    fun ⟨i,hi⟩ => ⟨p i,ZFSet.mem_range.2 ⟨i,rfl⟩,hi⟩⟩

/-- The union of an increasing chain of fewer than ν compatible partial functions. -/
theorem Valid.union_chain {ν : Cardinal.{u}} (hν : ν.IsRegular) {l h : ZFSet.{u}}
    {I : Type u} [LinearOrder I] (hI : #I < ν) {p : I → ZFSet.{u}} (hv : ∀ i, Valid ν l h (p i))
    (ha : ∀ i j, i ≤ j → p i ⊆ p j) : Valid ν l h (ZFSet.sUnion (ZFSet.range p)) := by
  let f (ij : Σ i, Shrink.{u} (p i).toSet) := groundElement (p ij.1) ij.2
  have eqn : ZFSet.sUnion (ZFSet.range p) = ZFSet.range f := by
    apply ZFSet.ext; intro z; rw [mem_union_range,ZFSet.mem_range]
    exact ⟨fun ⟨i,hi⟩ => ⟨⟨i,equivShrink _ ⟨z,hi⟩⟩,by simp [f,groundElement]⟩,
      fun ⟨⟨i,j⟩,he⟩ => ⟨i,he ▸ ((equivShrink _).symm j).2⟩⟩
  refine ⟨?_,?_,?_⟩
  · rw [eqn]
    apply (card_range_le f).trans_lt
    rw [mk_sigma]
    exact sum_lt_of_isRegular hν hI (fun i => (hv i).small)
  · intro z hz
    obtain ⟨i,hz⟩ := (mem_union_range p z).1 hz
    exact (hv i).entry _ hz
  · intro k x y hx hy
    obtain ⟨i,hi⟩ := (mem_union_range p _).1 hx
    obtain ⟨j,hj⟩ := (mem_union_range p _).1 hy
    exact (hv (max i j)).functional _ _ _ (ha _ _ (le_max_left _ _) hi) (ha _ _ (le_max_right _ _) hj)

/-- The collapse on any interval is internally <ν-closed in N. -/
theorem internallyClosed {N : Set ZFSet.{u}} (modN : ZFCMinus N) {ν : Cardinal.{u}}
    (hν : ν.IsRegular) (l h : ZFSet.{u}) :
    InternallyClosed N (collapse modN ν (aleph0_pos.trans_le hν.1) l h).code ν := by
  let D := collapse modN ν (aleph0_pos.trans_le hν.1) l h
  intro δ _ hd f hf ha
  let p := D.code ∘ f
  have hg : ZFSet.range p ∈ N := by simpa only [graphRange_graph] using modN.graphRange_mem hf
  have hv := Valid.union_chain hν ((mk_toType δ).trans_lt (lt_ord.1 hd))
    (fun i => (mem_carrier.1 (D.code_mem (f i))).2) (fun i j hij => ha hij)
  let q := ZFSet.sUnion (ZFSet.range p)
  let hq : q ∈ D.carrier := mem_carrier.2 ⟨modN.union_mem hg,hv⟩
  refine ⟨D.ofMem q hq,fun i => ?_⟩
  change p i ⊆ D.code (D.ofMem q hq)
  rw [D.code_ofMem]
  exact fun z hz => (mem_union_range p z).2 ⟨i,hz⟩

end
end Levy
