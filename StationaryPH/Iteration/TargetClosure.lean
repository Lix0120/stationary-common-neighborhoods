import StationaryPH.Iteration.AuxiliaryClosure
import StationaryPH.Forcing.InternalSequences
import StationaryPH.Forcing.GenericRestriction

namespace Levy.Embedding
open Set Cardinal Extraction Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {κ ν : Cardinal.{u}} {M N V : Set ZFSet.{u}} (E : Levy.Embedding ν κ M N)

/-- Ground countable closure of N makes the j(P) of N internally countably closed in V. -/
theorem image_internally_closed (hm : ν.IsRegular) (hu : ℵ₁ ≤ ν) (closed : ClosedSequencesIn V N ℵ₁) :
    InternallyClosed V E.cut.R.code ℵ₁ := by
  intro δ hδ hd f hg ant
  apply internallyClosed E.target hm E.cut.l E.cut.h δ hδ (hd.trans_le (ord_le_ord.2 hu)) f _ ant
  exact closed δ hd _ (fun i => E.targetR.conditions (f i)) hg

/-- In V[K], every countable sequence of elements of N is in N. -/
theorem target_closed_in_image (v : ZFCMinus V) (nV : N ⊆ V) (hm : ν.IsRegular) (hu : ℵ₁ ≤ ν)
    (closed : ClosedSequencesIn V N ℵ₁) (bound : ∃ b ∈ V, ∀ x ∈ N, x ∈ b)
    {J : Set E.cut.R.Condition} (gJ : GenericOver V E.cut.R.code J) :
    ClosedSequencesIn (extension V E.cut.R.code J) N ℵ₁ := by
  let pos : PosetIn V E.cut.R.code := ⟨fun p => nV (E.targetR.conditions p),nV E.targetR.carrier,nV E.targetR.order⟩
  intro δ hd f hf hg
  obtain ⟨a,ha,range⟩ := bound
  have hn : ZFSet.range (ordinalValue (K := δ.toType)) ∈ V := by
    rw [range_ordinalValue_principal (Ordinal.principalSegToType (hd.trans_le (ord_le_ord.2 hu)))]
    exact v.transitive (nV E.cut.index_mem) (ZFSet.mem_range.2 ⟨_,rfl⟩)
  exact closed δ hd f hf (pos.sequence_mem_of_internalClosure v E.cut.R.code_injective gJ (E.image_internally_closed hm hu closed)
    hd hn f a ha (fun i => range _ (hf i)) hg)

/-- Closure of N[K] under countable sequences in the ambient extension V[K]. -/
theorem target_closed_image (v : ZFCMinus V) (nV : N ⊆ V) (hm : ν.IsRegular) (hu : ℵ₁ ≤ ν)
    (closed : ClosedSequencesIn V N ℵ₁) (bound : ∃ b ∈ V, ∀ x ∈ N, x ∈ b)
    {J : Set E.cut.R.Condition} (gJ : GenericOver V E.cut.R.code J) (ambient : extension V E.cut.R.code J = Set.univ) :
    ClosedSequences N ℵ₁ ∧ ClosedOmega (extension N E.cut.R.code J) := by
  have cl := E.target_closed_in_image v nV hm hu closed bound gJ
  have nc : ClosedSequences N ℵ₁ := fun δ hd f hf => cl δ hd f hf (ambient.symm ▸ (show graph ordinalValue f ∈ Set.univ from trivial))
  exact ⟨nc,closedOmega_of_closedSequences aleph0_lt_aleph_one
    (closedSequences_extension E.target (E.targetR.conditions ⊤) ((gJ.of_subset nV).top_mem E.targetR) nc)⟩

end
end Levy.Embedding
