import StationaryPH.Roos.Complex

namespace Roos
open CategoryTheory Opposite
universe u v
noncomputable section
variable {P : Type u} [Preorder P] {G H : System.{u,v} P}

/-- The compatible tuples of an inverse system. -/
def sections (G : System P) : AddSubgroup ((x : P) → Obj G x) where
  carrier := {s | ∀ x y (h : x ≤ y), res G h (s y) = s x}
  zero_mem' _ _ _ := map_zero _
  add_mem' ha hb x y h := (map_add _ _ _).trans (congrArg₂ (· + ·) (ha x y h) (hb x y h))
  neg_mem' ha x y h := (map_neg _ _).trans (congrArg Neg.neg (ha x y h))

def mapSections (f : G ⟶ H) : sections G →+ sections H where
  toFun s := ⟨fun x => f.app (op x) (s.1 x),fun x y h => by
    change res H h (f.app (op y) (s.1 y)) = f.app (op x) (s.1 x)
    rw [← s.2 x y h]
    exact ConcreteCategory.congr_hom (f.naturality (homOfLE h).op).symm (s.1 y)⟩
  map_zero' := Subtype.ext (funext (fun _ => map_zero _))
  map_add' a b := Subtype.ext (funext (fun _ => map_add _ _ _))

@[simp] theorem mapSections_apply (f : G ⟶ H) (s : sections G) (x : P) :
    (mapSections f s).1 x = f.app (op x) (s.1 x) := rfl

end
end Roos
