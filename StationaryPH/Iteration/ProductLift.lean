import StationaryPH.Iteration.ModelInclusion
import StationaryPH.Iteration.CollapseCoordinate
import StationaryPH.Iteration.SecondLift

namespace Levy.Embedding
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {ν κ : Cardinal.{u}} {M N : Set ZFSet.{u}} (E : Embedding ν κ M N)

abbrev tailFilter (C : Set E.tailCut.P.Condition) (H' : Set E.tailCut.Q.Condition) :=
  {r : E.cut.Q.Condition | (E.tailCut.iso r).1 ∈ C ∧ (E.tailCut.iso r).2 ∈ H'}

/-- The filters on C and Q′ give the generic on Q. -/
theorem tailGeneric {G : Set E.cut.P.Condition} (gN : GenericOver N E.cut.P.code G)
    {C : Set E.tailCut.P.Condition} {H' : Set E.tailCut.Q.Condition}
    (genC : GenericOver (extension N E.cut.P.code G) E.tailCut.P.code C)
    (genH : GenericOver (extension (extension N E.cut.P.code G) E.tailCut.P.code C) E.tailCut.Q.code H') :
    GenericOver (extension N E.cut.P.code G) E.cut.Q.code (E.tailFilter C H') := by
  have sub := ground_subset_extension E.target (E.targetP.conditions ⊤) (gN.top_mem E.targetP)
  have NG := E.targetP.extension_zfc E.target E.cut.P.code_injective gN
  have qR := (E.cut.factors_mem (E.image_ground ▸ (E.j ⟨_,E.ground_mem⟩).2)).2
  have q := E.tailCut.factors_mem qR
  have p := E.tailCut.P.posetIn NG (sub q.1)
  have t := E.tailCut.Q.posetIn NG (sub q.2)
  exact genC.product NG p t E.tailCut.P.code_injective E.tailCut.Q.code_injective E.cut.Q.code_injective
    E.tailCut.iso (sub (E.tailCut.iso_graph_mem qR)) genH (p.extension_zfc NG E.tailCut.P.code_injective genC).separationReplacement

theorem project_tailFilter (G : Set E.cut.P.Condition) (C : Set E.tailCut.P.Condition) (H' : Set E.tailCut.Q.Condition)
    (hn : G.Nonempty) (hh : H'.Nonempty) : E.projectCoordinate '' (E.productFilter G (E.tailFilter C H')) = C := by
  ext q; constructor
  · rintro ⟨s,hs,rfl⟩; exact hs.2.1
  · intro hq; obtain ⟨p,hp⟩ := hn; obtain ⟨s,hs⟩ := hh
    refine ⟨E.cut.iso.symm (p,E.tailCut.iso.symm (q,s)),?_,?_⟩
    · change (E.cut.iso (E.cut.iso.symm _)).1 ∈ G ∧ (E.tailCut.iso (E.cut.iso (E.cut.iso.symm _)).2).1 ∈ C ∧ _
      simp only [OrderIso.apply_symm_apply]; exact ⟨hp,hq,hs⟩
    · simp [projectCoordinate]

/-- The first lift preserves the action of j on M, including every ordinal at most κ. -/
theorem lift_ground {G : Set E.cut.P.Condition} {H : Set E.cut.Q.Condition}
    (gM : GenericOver M E.cut.P.code G) (gN : GenericOver N E.cut.P.code G)
    (h : GenericOver (extension N E.cut.P.code G) E.cut.Q.code H) (x : M) :
    Elementary.map (E.lift gM gN h).embedding x.1 = (E.j x).1 := by
  have top : (E.j ⟨_,E.sourceP.conditions ⊤⟩).1 = E.cut.R.code ⊤ := by
    rw [← Elementary.map_val _ (E.sourceP.conditions ⊤),E.cut.P.code_top,E.cut.R.code_top]
    exact E.fixed _ ((ordinalSet_isOrdinal κ).mem_trans ZFSet.omega_zero (omega_mem_ordinalSet (E.infinite.trans_lt E.lt)))
  have hg := gM.top_mem E.sourceP
  have hx := ground_subset_extension E.source (E.sourceP.conditions ⊤) hg x.2
  rw [Elementary.map_val _ hx]
  exact (E.lift gM gN h).ground E.source E.target (E.sourceP.conditions ⊤) top hg
    ((E.productGeneric gN h).top_mem E.targetR) x hx

end
end Levy.Embedding
