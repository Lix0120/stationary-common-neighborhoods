import StationaryPH.Forcing.GroundBounded
import StationaryPH.Forcing.QuotientDistributive

namespace Forcing.ForcingProjection
open Set FirstOrder SetFormula Extraction.InternalSets Threading.Checked
universe u
noncomputable section
variable {P Q I : Type u} [Preorder P] [Preorder Q] (π : ForcingProjection Q P)

/-- The quotient Q/G, where G is the generic filter on P. -/
def quotientTags : SubsetName P Q := {v | v.2 = π.map v.1}

theorem forces_quotient (q : Q) (p : P) : π.quotientTags.Forces p q ↔ ∀ r ≤ p, ∃ s ≤ r, s ≤ π.map q := by
  constructor
  · intro h r hr
    obtain ⟨s,hs,t,ht,he⟩ := h r hr
    exact ⟨s,hs,(show t = π.map q from he) ▸ ht⟩
  · intro h r hr
    obtain ⟨s,hs,ht⟩ := h r hr; exact ⟨s,hs,π.map q,ht,rfl⟩

theorem eval_quotient {G : Set P} (q : Q) : (∃ t ∈ G, (q,t) ∈ π.quotientTags) ↔ π.map q ∈ G := by
  exact ⟨fun ⟨r,hr,he⟩ => (show r = π.map q from he) ▸ hr,fun h => ⟨_,h,rfl⟩⟩

variable [OrderTop P] {T : Set (Name P)} {M : Set ZFSet.{u}}

/-- Checked presentations of the index set, the poset, its order and its named quotient. -/
structure QuotientNames (π : ForcingProjection Q P) (m : Threading.Checked.Ground T M) (I : Type u) where
  idx : I → M
  obj : Q → M
  idxSet : T
  objSet : T
  idx_eq : idxSet.1 = check (ZFSet.range fun i => (idx i).1)
  obj_eq : objSet.1 = check (ZFSet.range fun x => (obj x).1)
  order : M
  edge : ∀ x y, ZFSet.pair (obj x).1 (obj y).1 ∈ order.1 ↔ x ≤ y
  quotient : T
  quotient_eq : quotient.1 = π.quotientTags.toName (fun x => (obj x).1)
  obj_inj : Function.Injective (fun x => (obj x).1)

namespace QuotientNames
variable {π} {m : Threading.Checked.Ground T M} (C : QuotientNames π m I)

def env (a : T) : Fin 5 → T := ![C.idxSet,C.objSet,m.checkedName C.order,C.quotient,a]

def edgeF {α : Type} (d i x : α) := (hasEdge (0 : Fin 3) 1 2).relabel ![d,i,x]

omit [OrderTop P] in
theorem holds_edgeF {α : Type} (d i x : α) (ρ : α → T) (p : P) :
    Holds T (edgeF d i x) ρ p ↔ Holds T (hasEdge (0 : Fin 3) 1 2) ![ρ d,ρ i,ρ x] p := by
  rw [edgeF,holds_relabel,show ρ ∘ ![d,i,x] = ![ρ d,ρ i,ρ x] by funext j; fin_cases j <;> rfl]

def dval (a : T) (i : I) (x : Q) (p : P) :=
  Holds T (hasEdge (0 : Fin 3) 1 2) ![a,m.checkedName (C.idx i),m.checkedName (C.obj x)] p

theorem checked_order (x y : Q) (p : P) :
    Holds T (hasEdge (0 : Fin 3) 1 2) ![m.checkedName C.order,m.checkedName (C.obj x),m.checkedName (C.obj y)] p ↔ x ≤ y := by
  let z : Fin 3 → M := ![C.order,C.obj x,C.obj y]
  have e : m.checkedName ∘ z = ![m.checkedName C.order,m.checkedName (C.obj x),m.checkedName (C.obj y)] := by funext j; fin_cases j <;> rfl
  rw [← e,m.absEdge 0 1 2 z p,realize_hasEdge m.transitive]
  exact C.edge x y

theorem checked_quotient (x : Q) (p : P) :
    (m.checkedName (C.obj x)).1.ForcesMem C.quotient.1 p ↔ ∀ r ≤ p, ∃ s ≤ r, s ≤ π.map x := by
  change (check (C.obj x).1).ForcesMem C.quotient.1 p ↔ _
  rw [C.quotient_eq,← SubsetName.forces_iff_mem _ C.obj_inj]
  exact π.forces_quotient x p

/-- Each indexed row is lower on the quotient. The parameters are I, Q, ≤, Q/G and the indexed collection. -/
def lowerF : Fml (Fin 5) :=
  allIn 0 fun a i => allIn (a 1) fun b x => allIn (b (a 1)) fun c y =>
    ((isMem (c x) (c (b (a 3))) ⊓ edgeF (c (b (a 2))) (c x) y) ⊓ edgeF (c (b (a 4))) (c (b i)) y).imp
      (edgeF (c (b (a 4))) (c (b i)) (c x))

/-- Each indexed row is dense on the quotient. -/
def denseF : Fml (Fin 5) :=
  allIn 0 fun a i => allIn (a 1) fun b x => (isMem x (b (a 3))).imp
    (exIn (b (a 1)) fun c y => (isMem y (c (b (a 3))) ⊓ edgeF (c (b (a 2))) y (c x)) ⊓ edgeF (c (b (a 4))) (c (b i)) y)

/-- The intersection of the indexed rows is dense on the quotient. -/
def intersectionF : Fml (Fin 5) :=
  allIn 1 fun a x => (isMem x (a 3)).imp (exIn (a 1) fun b y =>
    (isMem y (b (a 3)) ⊓ edgeF (b (a 2)) y (b x)) ⊓ allIn (b (a 0)) fun c i => edgeF (c (b (a 4))) i (c y))

end QuotientNames
end
end Forcing.ForcingProjection
