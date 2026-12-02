import StationaryPH.Iteration.FilterNameModel

namespace Forcing.BooleanLift
open Set Cardinal FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {κ : Cardinal.{u}} {M N : Set ZFSet.{u}} [Small.{u} N] {P Q R S : Type u}
variable [PartialOrder P] [OrderTop P] [PartialOrder Q] [OrderTop Q] [PartialOrder R] [OrderTop R] [Preorder S] [OrderTop S]
variable (A : BooleanLift κ M N P Q R)

/-- The lift of j is forced by the named j(P)-generic K whenever K contains the image of G. -/
def liftByName (K : GenericFilterName N A.r S) (master : ∀ p ∈ A.G, ∀ s : S, ∃ t ≤ s, K.mem t (A.axis p)) :
    ForcedEmbedding A.W κ S ⊤ := by
  let apply (x : A.W) : modelNames K.model (⊤ : S) := ⟨K.eval (A.name x).1,K.mem_model A.model A.pR A.hr _ _⟩
  have checked (z : M) : (apply ⟨z.1,ground_subset_extension A.ground (A.poset.conditions ⊤) (A.groundGeneric.top_mem A.poset) z.2⟩).1.ForcesEq
      (check (A.j z).1) ⊤ := by
    obtain ⟨p,hp,he⟩ := A.name_check z
    have hz := K.eq_iff (A.pR.atomicDefinability A.model A.hr) A.model.transitive (A.name ⟨z.1,ground_subset_extension A.ground (A.poset.conditions ⊤) (A.groundGeneric.top_mem A.poset) z.2⟩).2
      (A.model.checkCode_mem A.r (A.pR.conditions ⊤) (A.j z).2) ⊤
    exact Name.forcesEq_trans (hz.2 (fun s _ => by obtain ⟨t,ht,hm⟩ := master p hp s; exact ⟨t,ht,_,hm,he⟩)) (K.eval_check A.pR _ ⊤)
  refine { source := A.modelW,kappa_mem := A.kappaW,target := K.model,image := apply,
           transitive := fun a b s _ => K.model_transitive A.model A.pR A.hr a b s,elementary := ?_,fixed := ?_,moved := ?_ }
  · intro n φ x real
    obtain ⟨p,hp,h⟩ := A.forced φ x real
    exact (K.holds_model A.model A.pR A.hr φ (A.name ∘ x) ⊤).1 (fun s _ => by obtain ⟨t,ht,hm⟩ := master p hp s; exact ⟨t,ht,_,hm,h⟩)
  · intro i _
    have hi := A.ground.transitive A.kappa_mem (mem_subsetCode.2 ⟨i,trivial,rfl⟩)
    simpa only [A.fixed i hi] using checked ⟨_,hi⟩
  · exact Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_symm (checked ⟨_,A.kappa_mem⟩)) ((Name.forcesMem_check_iff _ _ ⊤).2 A.moved)

theorem liftByName_ground (K : GenericFilterName N A.r S) (master : ∀ p ∈ A.G, ∀ s : S, ∃ t ≤ s, K.mem t (A.axis p))
    (z : M) : ((A.liftByName K master).image ⟨z.1,ground_subset_extension A.ground (A.poset.conditions ⊤) (A.groundGeneric.top_mem A.poset) z.2⟩).1.ForcesEq
      (check (A.j z).1) ⊤ := by
  obtain ⟨p,hp,he⟩ := A.name_check z
  exact Name.forcesEq_trans ((K.eq_iff (A.pR.atomicDefinability A.model A.hr) A.model.transitive (A.name ⟨z.1,ground_subset_extension A.ground (A.poset.conditions ⊤) (A.groundGeneric.top_mem A.poset) z.2⟩).2
    (A.model.checkCode_mem A.r (A.pR.conditions ⊤) (A.j z).2) ⊤).2 (fun s _ => by obtain ⟨t,ht,hm⟩ := master p hp s; exact ⟨t,ht,_,hm,he⟩)) (K.eval_check A.pR _ ⊤)

end
end Forcing.BooleanLift
