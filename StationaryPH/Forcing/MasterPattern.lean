import StationaryPH.Forcing.LiftedName
import StationaryPH.Levy.Countable

namespace Forcing.ForcedEmbedding
open Set Cardinal FirstOrder Extraction Extraction.InternalSets SetFormula
universe u
variable {κ Λ : Cardinal.{u}} {W : Set ZFSet.{u}} {Q : Type u} [Preorder Q] [OrderTop Q] {p : Q}

/-- Lemma 2.5 applied below one condition forcing the elementary embedding. -/
theorem stationaryPattern_below (j : ForcedEmbedding W κ Q p) (hk : κ.IsRegular) (hl : ℵ₀ ≤ Λ) (hlt : Λ < κ)
    (hW : ClosedSequences W (Order.succ Λ)) (emb : W ↪ₑ[setLanguage] {x | HasHereditarySizeLE κ x})
    (inc : ∀ a, (emb a).1 = a.1) (hp : ∀ θ, ℵ₀ ≤ θ → θ < κ → θ ^< Λ < κ)
    (cl : ClosedBelow (Order.succ Λ) (univ : Set (Iic p))) (c : PairColoring κ.ord.toType Λ.ord.toType)
    (hc : Coding.coloringGraphWith (vertex κ) (vertex Λ) c ∈ W) :
    ∃ (B : Set κ.ord.toType) (i : Λ.ord.toType), StationaryPattern c i B := by
  let f := j.colorName hlt c hc
  letI : Nonempty (Iic p) := ⟨⟨p,le_rfl⟩⟩
  letI : Infinite κ.ord.toType := Cardinal.infinite_iff.mpr (by simpa using hk.1)
  apply Descent.stationaryPattern_of_decisions hk hl hlt hp cl c (fun q => Descent.assigned f q.1)
    (fun {_ _} h {_ _} H => Name.forcesMem_mono h H)
  · intro q x
    obtain ⟨r,hr,i,hi⟩ := j.total hlt c hc hk.1 hW q.1 q.2 x
    exact ⟨⟨r,hr.trans q.2⟩,hr,i,hi⟩
  · intro q t ht H
    apply stationary_of_elementary_hereditary j.source.transitive hk.1 emb inc j.kappa_mem
      (constraints_mem j.source j.kappa_mem hlt hW c hc t ht)
    apply j.restrictions hlt c hc hW (inferInstance : Nonempty κ.ord.toType) q.1 q.2 t ht
    apply (forcesSubset_check_left _ _ _).2
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_subsetCode.1 hz; exact H a ha

/-- The countable coloring case for a countably closed cone and a weak model closed under ω-sequences. -/
theorem stationaryPattern_countable (j : ForcedEmbedding W κ Q p) (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    (hW : ClosedOmega W) (emb : W ↪ₑ[setLanguage] {x | HasHereditarySizeLE κ x})
    (inc : ∀ a, (emb a).1 = a.1) (cl : ClosedBelow (ℵ₁ : Cardinal.{u}) (univ : Set (Iic p)))
    (c : PairColoring κ.ord.toType (ℵ₀ : Cardinal.{u}).ord.toType)
    (hc : Coding.coloringGraphWith (vertex κ) (vertex ℵ₀) c ∈ W) :
    ∃ (B : Set κ.ord.toType) (i : (ℵ₀ : Cardinal.{u}).ord.toType), StationaryPattern c i B := by
  have kW : Levy.ordinalSet κ ∈ W := by
    change ZFSet.range (vertex κ) ∈ W
    rw [range_eq_subsetCode]; exact j.kappa_mem
  have closure := Levy.closedSequences_alephOne j.source (succ_aleph0 ▸ Order.succ_le_of_lt hu) kW hW
  apply j.stationaryPattern_below hk le_rfl hu _ emb inc _ _ c hc
  · simpa only [succ_aleph0] using closure
  · intro θ hi hθ; simpa only [powerlt_aleph0 hi] using hθ
  · simpa only [succ_aleph0] using cl

end Forcing.ForcedEmbedding
