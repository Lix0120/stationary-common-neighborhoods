import StationaryPH.Roos.Complex
import Mathlib.Algebra.Category.Grp.EnoughInjectives
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

namespace Roos
open CategoryTheory Opposite Set
universe u
variable {P : Type u} [Preorder P]
noncomputable section

abbrev component {G H : System.{u,u} P} (f : G ⟶ H) (x : P) : Obj G x →+ Obj H x :=
  (f.app (op x)).hom

theorem component_res {G H : System.{u,u} P} (f : G ⟶ H) {x y : P} (h : x ≤ y) (a : Obj G y) :
    component f x (res G h a) = res H h (component f y a) :=
  ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) a

/-- The system of products over the principal initial segments of the index order. -/
def products (A : P → AddCommGrp.{u}) : System.{u,u} P where
  obj x := AddCommGrp.of ((b : Iic x.unop) → A b.1)
  map {x y} f := AddCommGrp.ofHom {
    toFun := fun a b => a ⟨b.1,b.2.trans (leOfHom f.unop)⟩
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

private def diagonal (A : P → AddCommGrp.{u}) (x : P) : Obj (products A) x →+ A x where
  toFun a := a ⟨x,le_rfl⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def toProducts {G : System.{u,u} P} {A : P → AddCommGrp.{u}} (f : ∀ x, Obj G x →+ A x) :
    G ⟶ products A where
  app x := AddCommGrp.ofHom {
    toFun := fun a b => f b.1 (res G b.2 a)
    map_zero' := by ext b; simp
    map_add' := by intro a b; ext t; simp }
  naturality {x y} g := by
    ext a
    funext b
    exact congrArg (f b.1) (res_trans G b.2 (leOfHom g.unop) a)

private theorem mono_toProducts {G : System.{u,u} P} {A : P → AddCommGrp.{u}} (f : ∀ x, Obj G x →+ A x)
    (hf : ∀ x, Function.Injective (f x)) : Mono (toProducts f) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro x
  apply (AddCommGrp.mono_iff_injective _).2
  intro a b he
  apply hf x.unop
  have eq := congrArg (fun c : (y : Iic x.unop) → A y.1 => c ⟨x.unop,le_rfl⟩) he
  change f x.unop (res G le_rfl a) = f x.unop (res G le_rfl b) at eq
  simpa only [res_refl] using eq

instance products_injective (A : P → AddCommGrp.{u}) [∀ x, Injective (A x)] : Injective (products A) where
  factors {X Y} g f hf := by
    let e (x : P) := g.app (op x) ≫ AddCommGrp.ofHom (diagonal A x)
    let t (x : P) := Injective.factorThru (e x) (f.app (op x))
    refine ⟨toProducts (fun x => (t x).hom),?_⟩
    ext x a
    funext b
    have he := ConcreteCategory.congr_hom (Injective.comp_factorThru (e b.1) (f.app (op b.1))) (res X b.2 a)
    have hg := congrArg (diagonal A b.1) (component_res g b.2 a)
    change t b.1 (res Y b.2 (component f x.unop a)) = _
    rw [← component_res]
    exact he.trans hg

/-- Inverse systems of small abelian groups over a small preorder have enough injectives. -/
instance systems_enoughInjectives : EnoughInjectives (System.{u,u} P) where
  presentation G := by
    let A (x : P) := Injective.under (Obj G x)
    let f (x : P) := (Injective.ι (Obj G x)).hom
    have inj (x : P) : Function.Injective (f x) :=
      (AddCommGrp.mono_iff_injective _).1 (inferInstance : Mono (Injective.ι (Obj G x)))
    exact ⟨{ J := products A, f := toProducts f, mono := mono_toProducts f inj }⟩

/-- Every one-cocycle with values in an injective inverse system is a coboundary. -/
theorem exact_of_injective (G : System.{u,u} P) [Injective G] (z : cocycles G) :
    ∃ a, coboundary G a = z := by
  let A (x : P) := Obj G x
  let η : G ⟶ products A := toProducts (fun _ => AddMonoidHom.id _)
  letI : Mono η := mono_toProducts _ (fun _ => Function.injective_id)
  let ρ := Injective.factorThru (𝟙 G) η
  have split (x : P) (b : Obj G x) : component ρ x (component η x b) = b :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Injective.comp_factorThru (𝟙 G) η) (op x)) b
  let a (x : P) : Obj (products A) x := fun b => -(z.val ⟨b.1,x,b.2⟩)
  refine ⟨fun x => component ρ x (a x),Subtype.ext ?_⟩
  funext e
  change component ρ e.src (a e.src) - res G e.le (component ρ e.tgt (a e.tgt)) = z.val e
  rw [← component_res,← map_sub,← split e.src (z.val e)]
  apply congrArg (component ρ e.src)
  funext b
  change -z.val ⟨b.1,e.src,b.2⟩ - -z.val ⟨b.1,e.tgt,b.2.trans e.le⟩ = res G b.2 (z.val e)
  rw [z.property b.1 e.src e.tgt b.2 e.le]
  abel

end
end Roos
