import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel

namespace Roos
open CategoryTheory Opposite
open scoped DirectSum
universe u v w
variable {P : Type u} [Preorder P]
noncomputable section

abbrev System (P : Type u) [Preorder P] := Pᵒᵖ ⥤ AddCommGrp.{v}
abbrev Obj (G : System P) (x : P) := G.obj (op x)
abbrev res (G : System P) {x y : P} (h : x ≤ y) : Obj G y →+ Obj G x :=
  (G.map (homOfLE h).op).hom

@[simp] theorem res_trans (G : System P) {x y z : P} (h : x ≤ y) (k : y ≤ z) (a : Obj G z) :
    res G h (res G k a) = res G (h.trans k) a :=
  ConcreteCategory.congr_hom (G.map_comp (homOfLE k).op (homOfLE h).op).symm a

@[simp] theorem res_refl (G : System P) (x : P) (a : Obj G x) : res G (le_refl x) a = a :=
  ConcreteCategory.congr_hom (G.map_id (op x)) a

structure Edge (P : Type u) [Preorder P] where
  src : P
  tgt : P
  le : src ≤ tgt

abbrev One (G : System P) := (e : Edge P) → Obj G e.src

/-- The degree-one cocycle group of the Roos complex of an inverse system. -/
def cocycles (G : System P) : AddSubgroup (One G) where
  carrier := {f | ∀ x y z (h : x ≤ y) (k : y ≤ z), f ⟨x,z,h.trans k⟩ = f ⟨x,y,h⟩ + res G h (f ⟨y,z,k⟩)}
  zero_mem' := by intro x y z h k; simp
  add_mem' := by
    intro f g hf hg x y z h k
    change f ⟨x,z,h.trans k⟩ + g ⟨x,z,h.trans k⟩ = (f ⟨x,y,h⟩ + g ⟨x,y,h⟩) + res G h (f ⟨y,z,k⟩ + g ⟨y,z,k⟩)
    rw [hf x y z h k,hg x y z h k,map_add]; abel
  neg_mem' := by
    intro f hf x y z h k
    change -(f ⟨x,z,h.trans k⟩) = -(f ⟨x,y,h⟩) + res G h (-(f ⟨y,z,k⟩))
    rw [hf x y z h k,map_neg]; abel

/-- Coboundaries of zero-cochains. -/
def coboundary (G : System P) : ((x : P) → Obj G x) →+ cocycles G where
  toFun f := ⟨fun e => f e.src - res G e.le (f e.tgt),by
    intro x y z h k; rw [map_sub,res_trans]; abel⟩
  map_zero' := Subtype.ext (by funext e; change 0 - res G e.le 0 = 0; simp)
  map_add' f g := Subtype.ext (by
    funext e; change (f e.src + g e.src) - res G e.le (f e.tgt + g e.tgt) = _; rw [map_add]; change _ = (f e.src - _) + (g e.src - _); abel)

abbrev H1 (G : System P) := cocycles G ⧸ (coboundary G).range

variable {J : Type w} (P' : J → Type u) [∀ j, Preorder (P' j)] (G : ∀ j, System.{u,v} (P' j))

attribute [-instance] CategoryTheory.pi' CategoryTheory.pi in
/-- The coordinatewise direct-sum system on the product of the index orders. -/
abbrev sumSystem : System.{max u w,max v w} ((j : J) → P' j) where
  obj x := AddCommGrp.of (⨁ j, Obj (G j) (x.unop j))
  map {x y} f := AddCommGrp.ofHom (DFinsupp.mapRange.addMonoidHom (fun j => res (G j) (leOfHom f.unop j)))
  map_id x := by ext a j; exact res_refl (G j) _ _
  map_comp f g := by ext a j; exact (res_trans (G j) _ _ _).symm

@[simp] theorem sumSystem_res {x y : (j : J) → P' j} (h : x ≤ y)
    (a : Obj (sumSystem P' G) y) (j : J) :
    res (sumSystem P' G) h a j = res (G j) (h j) (a j) := rfl

end
end Roos
