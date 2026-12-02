import StationaryPH.Iteration.FilterNameMaps

namespace Forcing.PartialProduct
open Set FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {P Q R S : Type u} [Preorder P] [OrderTop P] [Preorder Q] [Preorder R] [Preorder S]
variable (A : PartialProduct M P Q R)

private def fiberDense (D : Set R) := {q : Q | ∃ r ∈ D, (A.π r).1 ∈ A.G ∧ (A.π r).2 = q}

private theorem fiberDense_mem (D : Set R) (hd : subsetCode A.r D ∈ M) : subsetCode A.v (A.fiberDense D) ∈ extension M A.w A.G := by
  let U := A.pP.extension_zfc A.model A.hw A.generic
  let sub := ground_subset_extension A.model (A.pP.conditions ⊤) (A.generic.top_mem A.pP)
  let a (r : D) := A.r r.1
  let b (r : D) := prodCode A.w A.v (A.π r.1)
  have tr : Term (extension M A.w A.G) a b := by
    have f := Term.app (.param (sub A.iso_mem)) (Term.input (v := a) (W := extension M A.w A.G))
    simpa only [a,b,valueAt_graph A.hr,Function.comp_apply] using f
  have eq := restrict_image_eq (S := D) A.v (fun y => (A.π y).2) (fun y => (A.π y).1 ∈ A.G)
    (fun r => firstCoord (b r)) (fun r => secondCoord (b r)) (subsetCode A.w A.G)
    (fun r => by simpa only [b,prodCode,firstCoord_pair] using (val_mem_subsetCode A.hw (S := A.G) (a := (A.π r.1).1))) (fun r => secondCoord_pair _ _)
  exact eq ▸ restrict_image (a := a) U.separationReplacement (sub hd) tr.first tr.second (A.generic.code_mem_extension A.model A.pP)

private theorem fiberDense_dense (D : Set R) (hd : subsetCode A.r D ∈ M) (dense : ∀ r, ∃ t ≤ r, t ∈ D) :
    ∀ q : Q, ∃ t ≤ q, t ∈ A.fiberDense D := by
  intro q
  let p := A.π.symm (⊤,q)
  have h : A.π p = (⊤,q) := A.π.apply_symm_apply _
  obtain ⟨r,_,hr,hg,hq⟩ := A.project_dense hd p (h ▸ A.generic.top_mem A.pP) (fun r _ => dense r) q (h ▸ le_rfl)
  exact ⟨(A.π r).2,hq,r,hr,hg,rfl⟩

/-- The R-name of the generic filter corresponding to the ground G and a name for the next generic. -/
def namedProduct (g : GenericFilterName (extension M A.w A.G) A.v S) : GenericFilterName M A.r S where
  mem s r := (A.π r).1 ∈ A.G ∧ g.mem s (A.π r).2
  mono h hp := ⟨hp.1,g.mono h hp.2⟩
  up h hp := ⟨A.generic.up (A.π.monotone h).1 hp.1,g.up (A.π.monotone h).2 hp.2⟩
  directed := by
    intro s a b ha hb
    obtain ⟨p,hp,hpa,hpb⟩ := A.generic.dir _ ha.1 _ hb.1
    obtain ⟨t,ht,q,hqa,hqb,hm⟩ := g.directed ha.2 hb.2
    refine ⟨t,ht,A.π.symm (p,q),A.π.le_iff_le.1 ?_,A.π.le_iff_le.1 ?_,?_⟩
    · rw [A.π.apply_symm_apply]; exact ⟨hpa,hqa⟩
    · rw [A.π.apply_symm_apply]; exact ⟨hpb,hqb⟩
    · simpa only [A.π.apply_symm_apply] using And.intro hp hm
  meets D hd dense s := by
    obtain ⟨t,ht,_,⟨r,hr,hg,rfl⟩,hm⟩ := g.meets (A.fiberDense D) (A.fiberDense_mem _ hd) (A.fiberDense_dense _ hd dense) s
    exact ⟨t,ht,r,hr,hg,hm⟩

end
end Forcing.PartialProduct
