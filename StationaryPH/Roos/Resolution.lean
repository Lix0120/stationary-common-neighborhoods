import StationaryPH.Roos.Sections
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.Algebra.Category.Grp.Limits

namespace Roos
open CategoryTheory CategoryTheory.Limits Opposite
universe u v
noncomputable section
variable {P : Type u} [Preorder P] {G H : System.{u,v} P}

def resolutionCycles (I : InjectiveResolution G) := (mapSections (I.cocomplex.d 1 2)).ker

def resolutionBoundary (I : InjectiveResolution G) : sections (I.cocomplex.X 0) →+ resolutionCycles I :=
  (mapSections (I.cocomplex.d 0 1)).codRestrict _ fun s => by
    apply Subtype.ext; funext x
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (I.cocomplex.d_comp_d 0 1 2) (op x)) (s.1 x)
    exact h

abbrev resolutionH1 (I : InjectiveResolution G) := resolutionCycles I ⧸ (resolutionBoundary I).range

private def reindexSections (G : System P) : (G ⋙ forget AddCommGrp).sections ≃ sections G where
  toFun s := ⟨fun x => s.1 (op x),fun _ _ h => s.2 (homOfLE h).op⟩
  invFun s := ⟨fun x => s.1 x.unop,fun f => s.2 _ _ (leOfHom f.unop)⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [HasLimitsOfShape Pᵒᵖ AddCommGrp.{v}]

/-- The categorical inverse limit identifies with the group of compatible tuples. -/
def limitSections (G : System.{u,v} P) : ↥(limit G) ≃+ sections G where
  toEquiv := (Types.isLimitEquivSections (isLimitOfPreserves (forget AddCommGrp) (limit.isLimit G))).trans (reindexSections G)
  map_add' a b := Subtype.ext (funext fun x => (limit.π G (op x)).hom.map_add a b)

@[simp] theorem limitSections_apply (G : System.{u,v} P) (x : ↥(limit G)) (a : P) :
    (limitSections G x).1 a = limit.π G (op a) x := rfl

theorem limitSections_naturality (f : G ⟶ H) (x : ↥(limit G)) :
    limitSections H (lim.map f x) = mapSections f (limitSections G x) := by
  apply Subtype.ext; funext a
  exact ConcreteCategory.congr_hom (limMap_π f (op a)) x

instance lim_additive : (lim : System.{u,v} P ⥤ AddCommGrp.{v}).Additive where
  map_add := by
    intro F G f g; apply limit.hom_ext; intro j
    change limMap (f+g) ≫ limit.π G j = (limMap f + limMap g) ≫ limit.π G j
    rw [Preadditive.add_comp,limMap_π,limMap_π,limMap_π]
    exact Preadditive.comp_add _ _ _ (limit.π F j) (f.app j) (g.app j)

private abbrev sectionComplex (I : InjectiveResolution G) : CochainComplex AddCommGrp ℕ :=
  (lim.mapHomologicalComplex _).obj I.cocomplex

private abbrev short (I : InjectiveResolution G) := (sectionComplex I).sc' 0 1 2

private def cycleEquiv (I : InjectiveResolution G) : (short I).g.hom.ker ≃+ resolutionCycles I where
  toFun z := ⟨limitSections _ z.1,by
    change mapSections (I.cocomplex.d 1 2) (limitSections _ z.1) = 0
    rw [← limitSections_naturality,show lim.map (I.cocomplex.d 1 2) z.1 = 0 from z.prop,map_zero]⟩
  invFun z := ⟨(limitSections _).symm z.1,by
    apply (limitSections _).injective
    change limitSections _ (lim.map (I.cocomplex.d 1 2) ((limitSections _).symm z.1)) = limitSections _ 0
    rw [limitSections_naturality,AddEquiv.apply_symm_apply,map_zero]
    exact z.prop⟩
  left_inv z := Subtype.ext ((limitSections _).symm_apply_apply _)
  right_inv z := Subtype.ext ((limitSections _).apply_symm_apply _)
  map_add' z w := Subtype.ext (map_add (limitSections _) _ _)

private theorem cycleEquiv_boundary (I : InjectiveResolution G) (x : ↥(limit (I.cocomplex.X 0))) :
    cycleEquiv I ((short I).abToCycles x) = resolutionBoundary I (limitSections _ x) :=
  Subtype.ext (limitSections_naturality _ _)

variable [HasInjectiveResolutions (System.{u,v} P)]

/-- The quotient of the compatible 1-cocycles by compatible coboundaries computes the
first right derived functor of the categorical inverse limit. -/
def resolutionEquivRightDerived (I : InjectiveResolution G) :
    resolutionH1 I ≃+ ↥(((lim : System.{u,v} P ⥤ AddCommGrp.{v}).rightDerived 1).obj G) := by
  let S := short I
  have hr : S.abToCycles.range.map (cycleEquiv I) = (resolutionBoundary I).range := by
    ext z; constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩; exact ⟨limitSections _ x,(cycleEquiv_boundary I x).symm⟩
    · rintro ⟨s,rfl⟩
      let x := (limitSections _).symm s
      exact ⟨S.abToCycles x,⟨x,rfl⟩,(cycleEquiv_boundary I x).trans (congrArg _ ((limitSections _).apply_symm_apply s))⟩
  let e := QuotientAddGroup.congr S.abToCycles.range (resolutionBoundary I).range (cycleEquiv I) hr
  let h := I.isoRightDerivedObj (lim : System.{u,v} P ⥤ AddCommGrp.{v}) 1 ≪≫
    (sectionComplex I).homologyIsoSc' 0 1 2 (by simp) (by simp) ≪≫ S.abHomologyIso
  exact e.symm.trans h.addCommGroupIsoToAddEquiv.symm

end
end Roos
