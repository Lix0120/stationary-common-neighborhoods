import StationaryPH.Square.RudFormula

namespace Square.Jensen.Term
open Set Extraction.InternalSets
universe u
noncomputable section
variable {α : Type}

abbrev lift (t : Term α) : Term (Option α) := t.map some
abbrev bound : Term (Option α) := .var none

@[simp] theorem eval_lift (t : Term α) (w : Option α → ZFSet.{u}) :
    t.lift.eval w = t.eval (w ∘ some) := eval_map _ _ _

def sUnion (a : Term α) := union a bound
def singleton (t : Term α) := pair t t
def orderedPair (a b : Term α) := pair a.singleton (pair a b)
def image (a : Term α) (b : Term (Option α)) := union a b.singleton
def graph (a : Term α) (t : Term (Option α)) := a.image (orderedPair bound t)
def restrictEq (a b t : Term α) := union (a.one.inter (a.testEq b)) t.lift

@[simp] theorem eval_sUnion (a : Term α) (v : α → ZFSet.{u}) : a.sUnion.eval v = ZFSet.sUnion (a.eval v) := by
  apply ZFSet.ext; intro z
  rw [sUnion,mem_eval_union,ZFSet.mem_sUnion]; rfl

@[simp] theorem eval_singleton (a : Term α) (v : α → ZFSet.{u}) : a.singleton.eval v = {a.eval v} := by
  simp [singleton,eval]

@[simp] theorem eval_orderedPair (a b : Term α) (v : α → ZFSet.{u}) :
    (a.orderedPair b).eval v = ZFSet.pair (a.eval v) (b.eval v) := by
  simp only [orderedPair,eval,eval_singleton]; rfl

@[simp] theorem eval_image (a : Term α) (t : Term (Option α)) (v : α → ZFSet.{u}) :
    (a.image t).eval v = ZFSet.range (fun z : (a.eval v).toSet => t.eval (fun i => i.elim z.1 v)) := by
  apply ZFSet.ext; intro z
  rw [image,mem_eval_union,ZFSet.mem_range]
  simp only [eval_singleton,ZFSet.mem_singleton]
  exact ⟨fun ⟨s,hs,he⟩ => ⟨⟨s,hs⟩,he.symm⟩,fun ⟨s,he⟩ => ⟨s.1,s.2,he.symm⟩⟩

@[simp] theorem eval_graph (a : Term α) (t : Term (Option α)) (v : α → ZFSet.{u}) :
    (a.graph t).eval v = Extraction.InternalSets.graph (fun z : (a.eval v).toSet => z.1)
      (fun z => t.eval (fun i => i.elim z.1 v)) := by
  simp only [graph,eval_image,eval_orderedPair]
  rfl

@[simp] theorem mem_restrictEq (a b t : Term α) (v : α → ZFSet.{u}) (z : ZFSet.{u}) :
    z ∈ (restrictEq a b t).eval v ↔ a.eval v = b.eval v ∧ z ∈ t.eval v := by
  simp only [restrictEq,mem_eval_union,mem_inter,eval_one,ZFSet.mem_singleton,eval_lift]
  exact ⟨fun ⟨_,⟨rfl,h⟩,hy⟩ => ⟨(mem_testEq _ _ _).1 h,hy⟩,
    fun ⟨h,hy⟩ => ⟨∅,⟨rfl,(mem_testEq _ _ _).2 h⟩,hy⟩⟩

def coord (second : Bool) (p : Term α) := union p.sUnion
  (union p.lift.sUnion (restrictEq p.lift.lift (orderedPair bound.lift bound) (if second then bound else bound.lift)))

private theorem mem_pairUnion (x y : ZFSet.{u}) :
    x ∈ ZFSet.sUnion (ZFSet.pair x y) ∧ y ∈ ZFSet.sUnion (ZFSet.pair x y) := by
  have h : ({x,y} : ZFSet) ∈ ZFSet.pair x y := ZFSet.mem_pair.2 (Or.inr rfl)
  exact ⟨ZFSet.mem_sUnion_of_mem (ZFSet.mem_pair.2 (Or.inl rfl)) h,
    ZFSet.mem_sUnion_of_mem (ZFSet.mem_pair.2 (Or.inr rfl)) h⟩

theorem eval_coord_pair (b : Bool) (p : Term α) (v : α → ZFSet.{u}) (x y : ZFSet.{u})
    (hp : p.eval v = ZFSet.pair x y) : (coord b p).eval v = if b then y else x := by
  apply ZFSet.ext; intro s
  simp only [coord,mem_eval_union,eval_sUnion,mem_restrictEq,eval_orderedPair,eval_lift]
  change (∃ z ∈ ZFSet.sUnion (p.eval v), ∃ t ∈ ZFSet.sUnion (p.eval v),
    p.eval v = ZFSet.pair z t ∧ s ∈ (if b then bound else bound.lift).eval (fun i : Option (Option α) =>
      i.elim t (fun j => j.elim z v))) ↔ _
  rw [hp]
  constructor
  · rintro ⟨z,_,t,_,he,h⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.1 he
    cases b <;> exact h
  · intro h
    refine ⟨x,(mem_pairUnion x y).1,y,(mem_pairUnion x y).2,rfl,?_⟩
    cases b <;> exact h

def app (r x : Term α) := union r (union bound.sUnion (restrictEq bound.lift (orderedPair x.lift.lift bound) bound))

@[simp] theorem eval_app (r x : Term α) (v : α → ZFSet.{u}) : (r.app x).eval v = valueAt (r.eval v) (x.eval v) := by
  apply ZFSet.ext; intro z
  simp only [app,mem_eval_union,eval_sUnion,mem_restrictEq,eval_orderedPair,eval_lift,
    valueAt]
  conv_rhs => rw [ZFSet.mem_sUnion]; simp only [mem_sectionAt]
  change (∃ p ∈ r.eval v, ∃ y ∈ ZFSet.sUnion p, p = ZFSet.pair (x.eval v) y ∧ z ∈ y) ↔ _
  exact ⟨fun ⟨p,hp,y,_,he,hz⟩ => ⟨y,he ▸ hp,hz⟩,
    fun ⟨y,hp,hz⟩ => ⟨_,hp,y,(mem_pairUnion _ _).2,rfl,hz⟩⟩

end
end Square.Jensen.Term
