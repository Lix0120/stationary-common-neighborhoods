import StationaryPH.Roos.Connecting
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

namespace Roos
open CategoryTheory Opposite
universe u
noncomputable section
variable {P Q : Type u} [Preorder P] [Preorder Q] (π : Q →o P)

abbrev reindex : System.{u,u} P ⥤ System.{u,u} Q := (whiskeringLeft _ _ _).obj π.monotone.functor.op

instance reindex_additive : (reindex π).Additive where
  map_add := by intros; rfl

variable {G : System.{u,u} P} {H : System.{u,u} Q}

def reindexCocycle : cocycles G →+ cocycles ((reindex π).obj G) where
  toFun z := ⟨fun e => z.val ⟨π e.src,π e.tgt,π.monotone e.le⟩,
    fun _ _ _ h k => z.2 _ _ _ (π.monotone h) (π.monotone k)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def reindexSections (G : System.{u,u} P) : sections G →+ sections ((reindex π).obj G) where
  toFun s := ⟨fun x => s.val (π x),fun _ _ h => s.2 _ _ (π.monotone h)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

variable (f : (reindex π).obj G ⟶ H)

def mapOverH1 : H1 G →+ H1 H :=
  QuotientAddGroup.map _ _ ((mapCocycle f).comp (reindexCocycle π)) (by
    rintro z ⟨a,rfl⟩
    exact ⟨mapRows f (fun x => a (π x)),(map_coboundary f _).symm⟩)

variable (I : InjectiveResolution G) (J : InjectiveResolution H)

/-- A comparison of the two augmented resolutions through degree two, over a change of index. -/
structure ResolutionComparison where
  zero : (reindex π).obj (I.cocomplex.X 0) ⟶ J.cocomplex.X 0
  one : (reindex π).obj (I.cocomplex.X 1) ⟶ J.cocomplex.X 1
  two : (reindex π).obj (I.cocomplex.X 2) ⟶ J.cocomplex.X 2
  augmentation : (reindex π).map (I.ι.f 0) ≫ zero = f ≫ J.ι.f 0
  differential₀ : (reindex π).map (I.cocomplex.d 0 1) ≫ one = zero ≫ J.cocomplex.d 0 1
  differential₁ : (reindex π).map (I.cocomplex.d 1 2) ≫ two = one ≫ J.cocomplex.d 1 2

private theorem exact_reindex (S : ShortComplex (System.{u,u} P)) (ex : S.Exact) :
    (S.map (reindex π)).Exact := by
  exact ex.map _

/-- Extend the augmentation and the differentials into the injectives of the target resolution. -/
def resolutionComparison : ResolutionComparison π f I J := by
  let T := reindex π
  haveI : Mono (T.map (I.ι.f 0)) := (NatTrans.mono_iff_mono_app _).2 (fun x =>
    (inferInstance : Mono ((I.ι.f 0).app (op (π x.unop)))))
  let a := Injective.factorThru (f ≫ J.ι.f 0) (T.map (I.ι.f 0))
  have ha : T.map (I.ι.f 0) ≫ a = f ≫ J.ι.f 0 := Injective.comp_factorThru _ _
  let S₀ := (ShortComplex.mk _ _ I.ι_f_zero_comp_complex_d).map T
  have ex₀ : S₀.Exact := exact_reindex π _ I.exact₀
  have w₀ : S₀.f ≫ a ≫ J.cocomplex.d 0 1 = 0 := by
    change T.map (I.ι.f 0) ≫ a ≫ J.cocomplex.d 0 1 = 0
    rw [← Category.assoc,ha,Category.assoc,J.ι_f_zero_comp_complex_d,Limits.comp_zero]
  let b := ex₀.descToInjective _ w₀
  have hb : T.map (I.cocomplex.d 0 1) ≫ b = a ≫ J.cocomplex.d 0 1 := ex₀.comp_descToInjective _ _
  let S₁ := (ShortComplex.mk _ _ (I.complex_d_comp 0)).map T
  have ex₁ : S₁.Exact := exact_reindex π _ (I.exact_succ 0)
  have w₁ : S₁.f ≫ b ≫ J.cocomplex.d 1 2 = 0 := by
    change T.map (I.cocomplex.d 0 1) ≫ b ≫ J.cocomplex.d 1 2 = 0
    rw [← Category.assoc,hb,Category.assoc,J.complex_d_comp,Limits.comp_zero]
  exact ⟨a,b,ex₁.descToInjective _ w₁,ha,hb,ex₁.comp_descToInjective _ _⟩

end
end Roos
