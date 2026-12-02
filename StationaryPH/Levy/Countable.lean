import StationaryPH.Levy.Theorem

namespace Levy
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section

/-- For transitive weak κ-models, closure under ω-sequences gives closure at every countable ordinal. -/
theorem closedSequences_alephOne {κ : Cardinal.{u}} {M : Set ZFSet.{u}} (modM : ZFCMinus M)
    (hk : ℵ₁ ≤ κ) (hd : ordinalSet κ ∈ M) (hω : ClosedOmega M) : ClosedSequences M ℵ₁ := by
  intro δ hδ f hf
  let e := Ordinal.principalSegToType (hδ.trans_le (ord_le_ord.2 hk))
  have hidx (i : δ.toType) : ordinalValue i ∈ M := by
    rw [← ordinalValue_principal e i]
    exact modM.transitive hd (ZFSet.mem_range.2 ⟨e i,rfl⟩)
  let a (i : δ.toType) := ZFSet.pair (ordinalValue i) (f i)
  have ha (i) : a i ∈ M := modM.pairCode_mem (hidx i) (hf i)
  change ZFSet.range a ∈ M
  cases isEmpty_or_nonempty δ.toType with
  | inl h =>
    have he : ZFSet.range a = ∅ := (ZFSet.eq_empty _).2 fun z hz => by obtain ⟨i,_⟩ := ZFSet.mem_range.1 hz; exact h.false i
    exact he.symm ▸ modM.empty_mem
  | inr h =>
    letI : Nonempty δ.toType := h
    have hs : #δ.toType < ℵ₁ := (mk_toType δ).trans_lt (lt_ord.1 hδ)
    letI : Countable δ.toType := mk_le_aleph0_iff.1 (by simpa only [← succ_aleph0,Order.lt_succ_iff] using hs)
    obtain ⟨n,hn⟩ := exists_surjective_nat δ.toType
    have H := modM.graphRange_mem (hω (a ∘ n) (fun j => ha _))
    rw [graphRange_graph] at H
    have he : ZFSet.range (a ∘ n) = ZFSet.range a := by
      apply ZFSet.ext; intro z; rw [ZFSet.mem_range,ZFSet.mem_range]
      refine ⟨fun ⟨j,hj⟩ => ⟨n j,hj⟩,?_⟩; rintro ⟨i,rfl⟩; obtain ⟨j,rfl⟩ := hn i; exact ⟨j,rfl⟩
    exact he ▸ H

end
end Levy
