import StationaryPH.Forcing.ForcedEmbedding

namespace Forcing.ForcedEmbedding
open Set Cardinal FirstOrder Extraction Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {κ : Cardinal.{u}} {W : Set ZFSet.{u}} {Q : Type u} [Preorder Q] [OrderTop Q]
    {p : Q} (j : ForcedEmbedding W κ Q p)

theorem checked_mem (a : j.algebra) {x : κ.ord.toType} (hx : x ∈ a.1) :
    (j.checked x).1.ForcesMem (j.image (j.subsetVal a)).1 p := by
  let ρ : Fin 2 → W := ![j.ord x,j.subsetVal a]
  have H := j.elementary (isMem (0 : Fin 2) 1) ρ ((realize_isMem _ _ _).2 (mem_subsetCode.2 ⟨x,hx,rfl⟩))
  exact Name.forcesMem_congr (j.fixed x _) (Name.forcesEq_refl _ _) H

theorem bounded (a : j.algebra) (b : κ.ord.toType) (hb : ∀ y ∈ a.1, y < b) :
    ∀ q ≤ p, q ∉ (j.value a).val := by
  let ρ : Fin 2 → W := ![j.subsetVal a,j.ord b]
  have H := j.elementary (isSubset (0 : Fin 2) 1) ρ ((realize_isSubset j.source.transitive ρ 0 1).2 (fun y hy => by
    obtain ⟨x,hx,rfl⟩ := mem_subsetCode.1 hy; exact ordinalValue_mem.2 (hb _ hx)))
  unfold isSubset allIn at H
  intro q hq ha
  have h := ((holds_allSets _ _ _).1 H j.seed) q hq ha
  have h' := Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_mono hq (j.fixed b _)) h
  exact ZFSet.mem_asymm ((Name.forcesMem_check_iff (kappaSet κ) (vertex κ b) q).1 h') (mem_subsetCode.2 ⟨b,trivial,rfl⟩)

theorem club (a : j.algebra) (hC : IsClub a.1) (hne : Nonempty κ.ord.toType) : p ∈ (j.value a).val := by
  let ρ : Fin 2 → W := ![j.subsetVal a,j.k]
  have H := j.elementary (isClosed (0 : Fin 2) 1) ρ ((realize_isClosed j.source.transitive ρ 0 1).2 (SeedSystem.ordinalClosed_of_isClub hC))
  unfold isClosed allIn at H
  have H' := ((holds_allSets _ _ _).1 H j.seed) p le_rfl j.moved
  apply H' p le_rfl _ p le_rfl
  · apply (holds_allSets _ _ _).2
    intro y q hq hy
    change y.1.ForcesMem (check (kappaSet κ)) q at hy
    apply (holds_exIn _ _ _ _).2
    intro r hr
    obtain ⟨s,hs,x,hx,he⟩ := Name.dense_check_eq (Name.forcesMem_mono hr hy) r le_rfl
    obtain ⟨i,_,rfl⟩ := mem_subsetCode.1 hx
    obtain ⟨b,hb,hib⟩ := hC.unbounded i
    refine ⟨s,hs,j.checked b,Name.forcesMem_mono (hs.trans (hr.trans hq)) (j.checked_mem a hb),(holds_inf _ _ _ _).2 ⟨?_,?_⟩⟩
    · exact (Name.forcesMem_check_iff (vertex κ b) (kappaSet κ) s).2 (mem_subsetCode.2 ⟨b,trivial,rfl⟩)
    · change y.1.ForcesMem (check (vertex κ b)) s
      exact Name.forcesMem_congr (Name.forcesEq_symm he) (Name.forcesEq_refl _ _) ((Name.forcesMem_check_iff _ _ s).2 (ordinalValue_mem.2 hib))
  · apply (holds_exIn _ _ _ _).2
    intro q _
    exact ⟨q,le_rfl,j.checked hne.some,(Name.forcesMem_check_iff _ (kappaSet κ) _).2 (mem_subsetCode.2 ⟨_,trivial,rfl⟩),
      fun _ _ H => H⟩

end
end Forcing.ForcedEmbedding
