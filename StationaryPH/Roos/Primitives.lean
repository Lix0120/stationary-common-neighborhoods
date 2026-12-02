import StationaryPH.Roos.Injectives
import StationaryPH.Roos.Sections
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.Algebra.Homology.ShortComplex.Ab

namespace Roos
open CategoryTheory Opposite
universe u
variable {P : Type u} [Preorder P] {G E J : System.{u,u} P}
noncomputable section

def mapRows (i : G ⟶ E) : ((x : P) → Obj G x) →+ ((x : P) → Obj E x) where
  toFun a x := component i x (a x)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

def mapCocycle (i : G ⟶ E) : cocycles G →+ cocycles E where
  toFun z := ⟨fun e => component i e.src (z.1 e),by
    intro x y t h k
    simp only [z.2 x y t h k,map_add,component_res]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' a b := Subtype.ext (funext fun _ => map_add _ _ _)

theorem map_coboundary (i : G ⟶ E) (b : (x : P) → Obj G x) :
    mapCocycle i (coboundary G b) = coboundary E (mapRows i b) := by
  apply Subtype.ext
  funext e
  exact (map_sub _ _ _).trans (congrArg (fun v => component i e.src (b e.src) - v)
    (component_res i e.le (b e.tgt)))

/-- A one-cocycle and a primitive of its image. -/
def primitives (i : G ⟶ E) : AddSubgroup (cocycles G × ((x : P) → Obj E x)) :=
  ((mapCocycle i).comp (AddMonoidHom.fst _ _) -
    (coboundary E).comp (AddMonoidHom.snd _ _)).ker

theorem primitive_eq {i : G ⟶ E} (p : primitives i) :
    mapCocycle i p.1.1 = coboundary E p.1.2 := sub_eq_zero.mp p.2

theorem mk_primitive {i : G ⟶ E} {z : cocycles G} {a : (x : P) → Obj E x}
    (h : mapCocycle i z = coboundary E a) : (z,a) ∈ primitives i := sub_eq_zero.mpr h

theorem primitive_edge {i : G ⟶ E} (p : primitives i) (e : Edge P) :
    component i e.src (p.1.1.1 e) = p.1.2 e.src - res E e.le (p.1.2 e.tgt) :=
  congrArg (fun v : cocycles E => v.1 e) (primitive_eq p)

theorem compatible_iff (a : (x : P) → Obj E x) : a ∈ sections E ↔ coboundary E a = 0 := by
  constructor
  · intro ha; apply Subtype.ext; funext e; exact sub_eq_zero.mpr (ha e.src e.tgt e.le).symm
  · intro ha x y h
    exact (sub_eq_zero.mp (congrArg (fun v : cocycles E => v.val ⟨x,y,h⟩) ha)).symm

theorem component_zero_of_comp (i : G ⟶ E) (d : E ⟶ J) (h : i ≫ d = 0) (x : P) (v : Obj G x) :
    component d x (component i x v) = 0 :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h (op x)) v

theorem component_exact {S : ShortComplex (System.{u,u} P)} (h : S.Exact) (x : P) :
    (component S.g x).ker ≤ (component S.f x).range :=
  (ShortComplex.ab_exact_iff_ker_le_range _).1 (h.map ((evaluation _ AddCommGrp).obj (op x)))

/-- Lift the coboundary of a tuple to a cocycle in the kernel. -/
theorem exists_cocycle_of_section (i : G ⟶ E) (d : E ⟶ J)
    (inj : ∀ x, Function.Injective (component i x))
    (ex : ∀ x, (component d x).ker ≤ (component i x).range)
    (a : (x : P) → Obj E x) (h : mapRows d a ∈ sections J) :
    ∃ z : cocycles G, mapCocycle i z = coboundary E a := by
  let b := coboundary E a
  have lift (e : Edge P) : b.1 e ∈ (component i e.src).range := by
    apply ex e.src
    change component d e.src (a e.src - res E e.le (a e.tgt)) = 0
    rw [map_sub,component_res]
    exact sub_eq_zero.mpr (h e.src e.tgt e.le).symm
  choose z hz using lift
  refine ⟨⟨z,?_⟩,Subtype.ext (funext hz)⟩
  intro x y t h k
  apply inj x
  rw [map_add,component_res,hz ⟨x,t,h.trans k⟩,hz ⟨x,y,h⟩,hz ⟨y,t,k⟩]
  exact b.2 x y t h k

end
end Roos
