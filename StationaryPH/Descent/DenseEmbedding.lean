import StationaryPH.Descent.Distributive

namespace Descent
open Set Cardinal
universe u v w

/-- Distributivity is invariant under a dense order embedding. -/
theorem distributive_iff_of_dense_embedding {κ : Cardinal.{u}} {Q : Type v} {P : Type w}
    [Preorder Q] [Preorder P] (e : Q ↪o P) (dense : ∀ p, ∃ q, e q ≤ p) :
    Distributive κ Q ↔ Distributive κ P := by
  constructor
  · intro h J hJ D hO hD p
    obtain ⟨q,hq⟩ := dense p
    have hd (j : J) (q : Q) : ∃ q' ≤ q, e q' ∈ D j := by
      obtain ⟨r,hr,hDr⟩ := hD j (e q)
      obtain ⟨s,hs⟩ := dense r
      exact ⟨s,e.le_iff_le.1 (hs.trans hr),hO j hs hDr⟩
    obtain ⟨q',hq',hqD⟩ := h J hJ (fun j => e ⁻¹' D j) (fun j _ _ ht => hO j (e.monotone ht)) hd q
    exact ⟨e q',(e.monotone hq').trans hq,hqD⟩
  · intro h J hJ D hO hD q
    let E (j : J) := {p : P | ∃ s ∈ D j, p ≤ e s}
    have hd (j : J) (p : P) : ∃ p' ≤ p, p' ∈ E j := by
      obtain ⟨t,ht⟩ := dense p
      obtain ⟨s,hs,hsD⟩ := hD j t
      exact ⟨e s,(e.monotone hs).trans ht,s,hsD,le_rfl⟩
    have ho (j : J) : IsLowerSet (E j) := by
      rintro p r h ⟨s,hs,hr⟩
      exact ⟨s,hs,h.trans hr⟩
    obtain ⟨p,hp,hE⟩ := h J hJ E ho hd (e q)
    obtain ⟨t,ht⟩ := dense p
    refine ⟨t,e.le_iff_le.1 (ht.trans hp),fun j => ?_⟩
    obtain ⟨s,hs,hes⟩ := hE j
    exact hO j (e.le_iff_le.1 (ht.trans hes)) hs

end Descent
