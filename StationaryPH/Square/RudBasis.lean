import StationaryPH.Square.RudGraph

namespace Square.Jensen
open Set Extraction.InternalSets
universe u
noncomputable section

/-- A finite family of rudimentary operations on sets and graphs. -/
inductive Basis : Type
  | singleton | app | constGraph | pairGraph | diffGraph | domain | second | pull | unionGraph
  deriving DecidableEq, Fintype

namespace Basis
open Term

def term : Basis → Term (Fin 3)
  | .singleton => (Term.var 0).singleton
  | .app => (Term.var 0).app (.var 1)
  | .constGraph => (Term.var 0).graph (Term.var 1).lift
  | .pairGraph => (Term.var 0).graph (.pair ((Term.var 1).lift.app bound) ((Term.var 2).lift.app bound))
  | .diffGraph => (Term.var 0).graph (.diff ((Term.var 1).lift.app bound) ((Term.var 2).lift.app bound))
  | .domain => .union (.var 0) (((Term.var 1).lift.app bound).image (orderedPair bound.lift bound))
  | .second => (Term.var 0).graph (coord true bound)
  | .pull => (Term.var 0).graph ((Term.var 1).lift.app (coord false bound))
  | .unionGraph => (Term.var 0).graph (.union ((Term.var 1).lift.app bound)
      ((Term.var 2).lift.lift.app (orderedPair bound.lift bound)))

def eval (k : Basis) (a b c : ZFSet.{u}) := k.term.eval ![a,b,c]

private abbrev tab (d : ZFSet.{u}) (f : d.toSet → ZFSet.{u}) := Extraction.InternalSets.graph (fun i : d.toSet => i.1) f

private theorem eval_const (d a b : ZFSet.{u}) : Basis.constGraph.eval d a b = tab d (fun _ => a) := by
  simp only [Basis.eval,term,Term.eval_graph,Term.eval_lift]; rfl

private theorem eval_pair (d : ZFSet.{u}) (f g : d.toSet → ZFSet.{u}) :
    Basis.pairGraph.eval d (tab d f) (tab d g) = tab d (fun i => {f i,g i}) := by
  simp only [Basis.eval,term,Term.eval_graph]
  apply congrArg (Extraction.InternalSets.graph (fun i : d.toSet => i.1))
  funext i
  change _ = ({f i,g i} : ZFSet)
  simp only [Term.eval,Term.eval_app,Term.eval_lift]
  change ({valueAt (tab d f) i.1,valueAt (tab d g) i.1} : ZFSet) = _
  rw [valueAt_graph Subtype.val_injective,valueAt_graph Subtype.val_injective]

private theorem eval_diff (d : ZFSet.{u}) (f g : d.toSet → ZFSet.{u}) :
    Basis.diffGraph.eval d (tab d f) (tab d g) = tab d (fun i => f i \ g i) := by
  simp only [Basis.eval,term,Term.eval_graph]
  apply congrArg (Extraction.InternalSets.graph (fun i : d.toSet => i.1))
  funext i
  simp only [Term.eval,Term.eval_app,Term.eval_lift]
  change valueAt (tab d f) i.1 \ valueAt (tab d g) i.1 = _
  rw [valueAt_graph Subtype.val_injective,valueAt_graph Subtype.val_injective]

private def domainSet (d : ZFSet.{u}) (f : d.toSet → ZFSet.{u}) :=
  ZFSet.sUnion (ZFSet.range fun i : d.toSet => ZFSet.range (fun z : (f i).toSet => ZFSet.pair i.1 z.1))

private theorem mem_domain {d p : ZFSet.{u}} {f : d.toSet → ZFSet.{u}} :
    p ∈ domainSet d f ↔ ∃ i : d.toSet, ∃ z ∈ f i, ZFSet.pair i.1 z = p := by
  simp only [domainSet,ZFSet.mem_sUnion,ZFSet.mem_range]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,hz⟩
    obtain ⟨z,h⟩ := ZFSet.mem_range.1 hz
    exact ⟨i,z.1,z.2,h⟩
  · rintro ⟨i,z,hz,h⟩
    exact ⟨_,⟨i,rfl⟩,ZFSet.mem_range.2 ⟨⟨z,hz⟩,h⟩⟩

private theorem eval_domain (d : ZFSet.{u}) (f : d.toSet → ZFSet.{u}) (a : ZFSet.{u}) :
    Basis.domain.eval d (tab d f) a = domainSet d f := by
  apply ZFSet.ext; intro p
  simp only [Basis.eval,term,Term.mem_eval_union,Term.eval_image,Term.eval_app,Term.eval_orderedPair,
    Term.eval_lift,ZFSet.mem_range,mem_domain]
  constructor
  · rintro ⟨i,hi,hr⟩
    obtain ⟨z,he⟩ := hr
    refine ⟨⟨i,hi⟩,z.1,?_,he⟩
    have hv := z.2
    simp only [Term.eval_app,Term.eval_lift] at hv
    exact (valueAt_graph Subtype.val_injective (f := f) ⟨i,hi⟩) ▸ hv
  · rintro ⟨i,z,hz,he⟩
    refine ⟨i.1,i.2,⟨z,?_⟩,he⟩
    simp only [Term.eval_app,Term.eval_lift]
    exact (valueAt_graph Subtype.val_injective (f := f) i).symm ▸ hz

private def left {d : ZFSet.{u}} {f : d.toSet → ZFSet.{u}} (p : (domainSet d f).toSet) : d.toSet :=
  ⟨firstCoord p.1,by obtain ⟨i,z,_,he⟩ := mem_domain.1 p.2; rw [← he,firstCoord_pair]; exact i.2⟩

private theorem left_pair {d : ZFSet.{u}} {f : d.toSet → ZFSet.{u}} (i : d.toSet) (z : (f i).toSet) :
    left (⟨ZFSet.pair i.1 z.1,mem_domain.2 ⟨i,z.1,z.2,rfl⟩⟩ : (domainSet d f).toSet) = i :=
  Subtype.ext (firstCoord_pair _ _)

private theorem eval_second (d : ZFSet.{u}) (f : d.toSet → ZFSet.{u}) :
    Basis.second.eval (domainSet d f) d d = tab (domainSet d f) (fun p => secondCoord p.1) := by
  simp only [Basis.eval,term,Term.eval_graph]
  apply congrArg (Extraction.InternalSets.graph (fun p : (domainSet d f).toSet => p.1))
  funext p
  obtain ⟨i,z,_,he⟩ := mem_domain.1 p.2
  rw [Term.eval_coord_pair true _ _ i.1 z (by exact he.symm),← he,secondCoord_pair]; rfl

private theorem eval_pull (d : ZFSet.{u}) (f g : d.toSet → ZFSet.{u}) :
    Basis.pull.eval (domainSet d f) (tab d g) d = tab (domainSet d f) (fun p => g (left p)) := by
  simp only [Basis.eval,term,Term.eval_graph]
  apply congrArg (Extraction.InternalSets.graph (fun p : (domainSet d f).toSet => p.1))
  funext p
  obtain ⟨i,z,hz,he⟩ := mem_domain.1 p.2
  rw [Term.eval_app]
  change valueAt (tab d g) ((Term.coord false Term.bound).eval (fun i : Option (Fin 3) => i.elim p.1 ![domainSet d f,tab d g,d])) = _
  rw [Term.eval_coord_pair false _ _ i.1 z (by exact he.symm)]
  change valueAt (tab d g) i.1 = g (left p)
  rw [valueAt_graph Subtype.val_injective]
  exact congrArg g (Subtype.ext (by change i.1 = firstCoord p.1; rw [← he,firstCoord_pair]))

private theorem eval_union (d : ZFSet.{u}) (f : d.toSet → ZFSet.{u}) (h : (domainSet d f).toSet → ZFSet.{u}) :
    Basis.unionGraph.eval d (tab d f) (tab _ h) = tab d (fun i => ZFSet.sUnion (ZFSet.range fun z : (f i).toSet =>
      h ⟨ZFSet.pair i.1 z.1,mem_domain.2 ⟨i,z.1,z.2,rfl⟩⟩)) := by
  simp only [Basis.eval,term,Term.eval_graph]
  apply congrArg (Extraction.InternalSets.graph (fun i : d.toSet => i.1))
  funext i; apply ZFSet.ext; intro t
  simp only [Term.mem_eval_union,Term.eval_app,Term.eval_orderedPair,Term.eval_lift]
  change (∃ z ∈ valueAt (tab d f) i.1, t ∈ valueAt (tab _ h) (ZFSet.pair i.1 z)) ↔ _
  rw [valueAt_graph Subtype.val_injective,ZFSet.mem_sUnion]
  simp only [ZFSet.mem_range]
  constructor
  · rintro ⟨z,hz,ht⟩
    let p : (domainSet d f).toSet := ⟨ZFSet.pair i.1 z,mem_domain.2 ⟨i,z,hz,rfl⟩⟩
    exact ⟨h p,⟨⟨z,hz⟩,rfl⟩, (valueAt_graph Subtype.val_injective (f := h) p) ▸ ht⟩
  · rintro ⟨_,⟨z,rfl⟩,ht⟩
    let p : (domainSet d f).toSet := ⟨ZFSet.pair i.1 z.1,mem_domain.2 ⟨i,z.1,z.2,rfl⟩⟩
    exact ⟨z.1,z.2,(valueAt_graph Subtype.val_injective (f := h) p).symm ▸ ht⟩

/-- Closure under the finite list of operations. -/
def ClosedUnder (A : Set ZFSet.{u}) : Prop :=
  ∀ (k : Basis) {x y z}, x ∈ A → y ∈ A → z ∈ A → k.eval x y z ∈ A

private theorem tab_eval {A : Set ZFSet.{u}} (closed : ClosedUnder A) {n : ℕ} (k : Rud n)
    {d : ZFSet.{u}} (hd : d ∈ A) (v : Fin n → d.toSet → ZFSet.{u}) (hv : ∀ i, tab d (v i) ∈ A) :
    tab d (fun s => k.eval (fun i => v i s)) ∈ A := by
  induction k generalizing d with
  | proj i => exact hv i
  | diff i j => exact eval_diff d (v i) (v j) ▸ closed .diffGraph hd (hv i) (hv j)
  | pair i j => exact eval_pair d (v i) (v j) ▸ closed .pairGraph hd (hv i) (hv j)
  | comp g h ihg ih => exact ihg hd _ (fun i => ih i hd v hv)
  | @union n g ih =>
    let f := v 0
    let D := domainSet d f
    have hD : D ∈ A := by
      change domainSet d f ∈ A
      rw [← eval_domain d f d]
      exact closed .domain hd (hv 0) hd
    let y : Fin (n+1) → D.toSet → ZFSet := Fin.cons (fun p => secondCoord p.1)
      (fun i p => v i.succ (left p))
    have hy : ∀ i, tab D (y i) ∈ A := Fin.forall_fin_succ.2
      ⟨eval_second d f ▸ closed .second hD hd hd,
       fun i => eval_pull d f (v i.succ) ▸ closed .pull hD (hv i.succ) hd⟩
    let h := fun p : D.toSet => g.eval (fun i => y i p)
    have hh : tab D h ∈ A := ih hD y hy
    have hu := eval_union d f h ▸ closed .unionGraph hd (hv 0) hh
    convert hu using 1
    apply congrArg (Extraction.InternalSets.graph (fun i : d.toSet => i.1))
    funext s
    apply congrArg ZFSet.sUnion
    apply congrArg ZFSet.range
    funext z
    apply congrArg (Rud.eval g)
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (secondCoord_pair s.1 z.1).symm
    · exact congrArg (v j.succ) (left_pair s z).symm

theorem of_closed {A : Set ZFSet.{u}} (hA : Closed A) : ClosedUnder A := by
  intro k a b c ha hb hc
  have hv : ∀ i : Fin 3, ![a,b,c] i ∈ A := by intro i; fin_cases i <;> assumption
  have h := hA (Term.code id k.term) _ hv
  rwa [Term.eval_code] at h

/-- Closure under the finite basis is equivalent to closure under the rudimentary schemata. -/
theorem closed_iff {A : Set ZFSet.{u}} (hA : A.Nonempty) : Closed A ↔ ClosedUnder A := by
  refine ⟨of_closed,?_⟩
  rintro h n g v hv
  obtain ⟨a,ha⟩ := hA
  have hd : ({a} : ZFSet) ∈ A := by
    have := h .singleton ha ha ha
    simpa only [Basis.eval,term,Term.eval_singleton] using this
  let d : ZFSet := {a}
  let s : d.toSet := ⟨a,ZFSet.mem_singleton.2 rfl⟩
  have hconst (i) : tab d (fun _ => v i) ∈ A := eval_const d (v i) a ▸ h .constGraph hd (hv i) ha
  have hg := tab_eval h g hd (fun i _ => v i) hconst
  have hh := h .app hg ha ha
  have he : Basis.app.eval (tab d (fun _ => g.eval v)) a a = g.eval v := by
    simp only [Basis.eval,term,Term.eval_app]
    exact valueAt_graph Subtype.val_injective (f := fun _ : d.toSet => g.eval v) s
  exact he ▸ hh

end Basis
end
end Square.Jensen
