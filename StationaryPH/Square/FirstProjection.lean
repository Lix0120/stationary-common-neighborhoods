import StationaryPH.Square.NewSubsetHull

namespace Square.Jensen.Projection
open Set Function Extraction.InternalSets
open Constructible (ordinal mem_ordinal)
open OrdinalPairs (Index ord ord_mem ord_inj)
open private Projection.evaluation Projection.evaluation_unique from StationaryPH.Square.BoundedSurjection
open private Projection.pull from StationaryPH.Square.OrdinalProjection
open scoped Ordinal
universe u
noncomputable section

theorem projects_self (α : Ordinal.{u}) : Projects α (ordinal (ω*α)) := by
  let E := levelEnumeration α
  refine ⟨_,E.definable,?_,?_⟩
  · rintro x y z _ ⟨i,ei,ey⟩ ⟨j,ej,ez⟩
    exact ey.trans ((congrArg E.value (ord_inj α (ei.symm.trans ej))).trans ez.symm)
  · intro y
    obtain ⟨i,hi⟩ := E.onto y
    exact ⟨⟨_,ord_mem i⟩,mem_ordinal.2 ⟨_,i.2,rfl⟩,i,rfl,hi.symm⟩

private theorem of_paramImage {α γ : Ordinal.{u}} (lt : γ < α) (p : (level α).toSet)
    (eq : Skolem.image ∅ α (Skolem.paramSeed (level γ).toSet p.1) = (level α).toSet) :
    Projects α (ordinal (ω*γ)) := by
  apply Projection.pull lt (fun _ hx => hx) (level_mem_level lt)
  let V := Fin 2 ⊕ Fin 4
  let a : Fin 2 → V := Sum.inl
  let b : Fin 4 → V := Sum.inr
  let F := (SigmaAt.uniform _ (SigmaDef.pair.{u} (a 0) (b 0) (b 1))).conj ((SigmaAt.eqConst (b 2) p).conj
    ((SigmaAt.uniform _ (SigmaDef.pair (b 3) (b 1) (b 2))).conj (SigmaAt.uniform _ (SigmaDef.graphAt (b 0) (b 3) (a 1)))))
  refine ⟨_,F.exTuple,?_,?_⟩
  · rintro x y z _ ⟨f,ef,pf,vf,hf⟩ ⟨g,eg,pg,vg,hg⟩
    change x.1 = ZFSet.pair (f 0).1 (f 1).1 at ef
    change x.1 = ZFSet.pair (g 0).1 (g 1).1 at eg
    change f 2 = p at pf; change g 2 = p at pg
    change (f 3).1 = ZFSet.pair (f 1).1 (f 2).1 at vf
    change (g 3).1 = ZFSet.pair (g 1).1 (g 2).1 at vg
    change Projection.evaluation α ∅ (f 0) (f 3) y at hf
    change Projection.evaluation α ∅ (g 0) (g 3) z at hg
    obtain ⟨e0,e1⟩ := ZFSet.pair_inj.1 (eg.symm.trans ef)
    rw [pg,← pf,e1,← vf] at vg
    rw [show g 0 = f 0 from Subtype.ext e0,show g 3 = f 3 from Subtype.ext vg] at hg
    exact Projection.evaluation_unique hf hg
  · intro y
    obtain ⟨i,t,z,⟨s,es⟩,hi,ez⟩ : y.1 ∈ Skolem.image ∅ α (Skolem.paramSeed (level γ).toSet p.1) := eq.symm ▸ y.2
    have hn : natCode i ∈ level γ := Expression.natCode_mem_closed (level_closed γ) ⟨s.1,s.2⟩ i
    let n : (level α).toSet := ⟨natCode i,level_mono lt.le hn⟩
    let s' : (level α).toSet := ⟨s.1,level_mono lt.le s.2⟩
    let w := Skolem.ParamImage.pair n s'
    have e : z = y := Subtype.ext ez
    subst z
    exact ⟨w,Closed.pairCode (level_closed _) hn s.2,![n,s',p,t],rfl,rfl,es.symm,Skolem.value_eq_some.1 hi⟩

/-- Jensen, Lemma 3.1 for Σ₁. A new Σ₁ subset of Jγ gives a partial
Σ₁ function from ωγ onto Jα. -/
theorem of_new_subset {α γ : Ordinal.{u}} (le : γ ≤ α) {B : ZFSet.{u}} (sub : B ⊆ level γ)
    (missing : B ∉ level α) (defB : SigmaAt α (fun v : Unit → (level α).toSet => (v ()).1 ∈ B)) :
    Projects α (ordinal (ω*γ)) := by
  rcases le.eq_or_lt with rfl|lt
  · exact projects_self _
  rcases eq_or_lt_of_le (Ordinal.zero_le γ) with e|pos
  · subst γ
    have hb : B = ∅ := ZFSet.ext (fun x => ⟨fun hx => level_zero ▸ sub hx,fun hx => (ZFSet.not_mem_empty _ hx).elim⟩)
    exact (missing (hb.symm ▸ level_zero ▸ level_mem_level lt)).elim
  obtain ⟨p,eq⟩ := Skolem.newSubset_image pos lt.le sub missing defB
  exact of_paramImage lt p eq

end
end Square.Jensen.Projection
