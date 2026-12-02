import StationaryPH.Square.FiniteStages
import StationaryPH.Square.UniversalSatisfaction
import StationaryPH.Forcing.SeedComplete

namespace Square.Jensen
open Set Function Extraction.InternalSets
open CanonicalOrder (HasPredecessors before)
open private Forcing.mem_natCode from StationaryPH.Forcing.SeedComplete
universe u
noncomputable section
namespace FiniteIndex
open Term

def natEquiv (n : ℕ) : Fin n ≃ (natCode.{u} n).toSet := Equiv.ofBijective
  (fun i : Fin n => (⟨natCode i.val,(Forcing.mem_natCode _ _).2 ⟨i.val,i.isLt,rfl⟩⟩ : (natCode.{u} n).toSet))
  ⟨fun _ _ e => Fin.ext (Coding.natCode_injective (congrArg Subtype.val e)),
    fun z => by obtain ⟨i,hi,e⟩ := (Forcing.mem_natCode _ _).1 z.2; exact ⟨⟨i,hi⟩,Subtype.ext e⟩⟩

def bijects (f n p : ZFSet.{u}) : Prop :=
  (∀ i ∈ n, valueAt f i ∈ p) ∧ (∀ x ∈ p, ∃ i ∈ n, valueAt f i = x) ∧
    ∀ i ∈ n, ∀ j ∈ n, valueAt f i = valueAt f j → i = j

private theorem bBijects : Bounded (fun v : Fin 3 → ZFSet.{u} => bijects (v 0) (v 1) (v 2)) := by
  let f : Term (Fin 3) := .var 0
  have dom := Bounded.all (1 : Fin 3) (simple_mem (f.lift.app bound).simple (simple_var (some 2)))
  have sur := Bounded.all (2 : Fin 3) ((simple_var (some (1 : Fin 3))).exists_mem id
    (simple_eq (f.lift.lift.app bound).simple (simple_var (some none))))
  have inj := Bounded.all (1 : Fin 3) (Bounded.all (some 1)
    ((simple_eq (f.lift.lift.app bound.lift).simple (f.lift.lift.app bound).simple).imp
      (simple_eq (simple_var (some none)) (simple_var none))))
  refine (dom.conj (sur.conj inj)).congr fun _ => ?_
  simp only [bijects,eval_app,eval_lift,Term.bound,f,Term.eval,Function.comp_apply,id_eq,env,Option.elim_none,Option.elim_some]

private theorem equiv_of_bijects {f n p : ZFSet.{u}} (h : bijects f n p) : Nonempty (n.toSet ≃ p.toSet) := by
  let e (i : n.toSet) : p.toSet := ⟨valueAt f i.1,h.1 i.1 i.2⟩
  refine ⟨Equiv.ofBijective e ⟨fun i j eq => Subtype.ext (h.2.2 i.1 i.2 j.1 j.2 (congrArg Subtype.val eq)),?_⟩⟩
  intro z
  obtain ⟨i,hi,eq⟩ := h.2.1 z.1 z.2
  exact ⟨⟨i,hi⟩,Subtype.ext eq⟩

private theorem exists_bijects {α : Ordinal.{u}} {n : ℕ} {p : ZFSet.{u}} (hp : p ∈ level α)
    (e : Fin n ≃ p.toSet) : ∃ f ∈ level α, bijects f (natCode n) p := by
  let f := graph (fun i : Fin n => natCode i.val) (fun i => (e i).1)
  have inj : Injective (fun i : Fin n => natCode.{u} i.val) := Coding.natCode_injective.comp Fin.val_injective
  have eval (i : Fin n) : valueAt f (natCode i.val) = (e i).1 := valueAt_graph inj i
  have nw : (level α).toSet.Nonempty := ⟨p,hp⟩
  have hf : f ∈ level α := Satisfaction.range_fin_mem (level_closed _) nw _ (fun i =>
    Closed.pairCode (level_closed _) (Expression.natCode_mem_closed (level_closed _) nw _) (level_transitive α _ hp (e i).2))
  refine ⟨f,hf,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := (Forcing.mem_natCode _ _).1 hi
    exact (eval ⟨j,hj⟩).symm ▸ (e ⟨j,hj⟩).2
  · intro y hy
    let i := e.symm ⟨y,hy⟩
    exact ⟨natCode i.val,(Forcing.mem_natCode _ _).2 ⟨_,i.isLt,rfl⟩,(eval i).trans (congrArg Subtype.val (e.apply_symm_apply _))⟩
  · intro i hi j hj eq
    obtain ⟨a,ha,rfl⟩ := (Forcing.mem_natCode _ _).1 hi
    obtain ⟨b,hb,rfl⟩ := (Forcing.mem_natCode _ _).1 hj
    have e' : e ⟨a,ha⟩ = e ⟨b,hb⟩ := Subtype.ext ((eval ⟨a,ha⟩).symm.trans (eq.trans (eval ⟨b,hb⟩)))
    exact congrArg (fun i : Fin n => natCode i.val) (e.injective e')

def indexes (n : ℕ) (x : ZFSet.{u}) := ∃ p : ZFSet.{u}, HasPredecessors x p ∧ Nonempty (Fin n ≃ p.toSet)

private theorem no_equiv {n : ℕ} {p q : Set ZFSet.{u}} (h : p ⊂ q) (a : Fin n ≃ p) (b : Fin n ≃ q) : False := by
  let inc (x : p) : q := ⟨x.1,h.le x.2⟩
  have hinj : Injective inc := fun _ _ e => Subtype.ext (congrArg (fun x : q => x.1) e)
  let f := b.symm ∘ inc ∘ a
  have sur : Surjective f := Finite.surjective_of_injective (b.symm.injective.comp (hinj.comp a.injective))
  obtain ⟨z,hz,hp⟩ := Set.exists_of_ssubset h
  obtain ⟨i,eq⟩ := sur (b.symm ⟨z,hz⟩)
  have val := congrArg (fun x : q => x.1) (b.symm.injective eq)
  change (a i).1 = z at val
  exact hp (val ▸ (a i).2)

theorem unique {α : Ordinal.{u}} {x y : ZFSet.{u}} (hx : x ∈ level α) (hy : y ∈ level α) {n : ℕ} (ex : indexes n x) (ey : indexes n y) : x = y := by
  let R := fun i j : (level α).toSet => before i.1 j.1
  letI := CanonicalOrder.wellOrder α
  obtain ⟨p,hp,⟨a⟩⟩ := ex
  obtain ⟨q,hq,⟨b⟩⟩ := ey
  rcases trichotomous_of R ⟨x,hx⟩ ⟨y,hy⟩ with lt | eq | lt
  · exact False.elim (no_equiv (CanonicalOrder.predecessors_ssubset hx hy hp hq lt) a b)
  · exact congrArg Subtype.val eq
  · exact False.elim (no_equiv (CanonicalOrder.predecessors_ssubset hy hx hq hp lt) b a)

theorem exists_index {x : ZFSet.{u}} (hx : x ∈ level 1) : ∃ n : ℕ, indexes n x := by
  obtain ⟨p,_,hp⟩ := CanonicalOrder.predecessors_mem hx
  letI := (CanonicalOrder.finite_predecessors hx hp).fintype
  exact ⟨_,p,hp,⟨(Fintype.equivFin p.toSet).symm⟩⟩

private def box {ι : Type} (i : ι) : Option (Option (Option ι)) := some (some (some i))

/-- A natural number indexes a hereditarily finite code by the size of its initial segment. -/
def matrix : Delta (Fin 3) :=
  let w : Fin 3 := 0
  let χ := (CanonicalOrder.matrix.{u}.map ![some none,box (2 : Fin 3),some (some none)]).conj
    (bBijects.{u}.choose.map ![none,box 1,some (some none)])
  (Delta.all w ((Delta.all (some w) ((Delta.all (some (some w)) χ.neg).neg.neg)).neg.neg)).neg

private theorem eval_matrix (w n x : ZFSet.{u}) : matrix.{u}.eval ![w,n,x] ↔
    ∃ p ∈ w, ∃ g ∈ w, ∃ f ∈ w, CanonicalOrder.matrix.{u}.eval ![g,x,p] ∧ bijects f n p := by
  simp only [matrix,Delta.eval,Delta.eval_map,not_forall,Classical.not_imp,not_not,exists_prop]
  apply exists_congr; intro p; apply and_congr_right; intro _
  apply exists_congr; intro g; apply and_congr_right; intro _
  apply exists_congr; intro f; apply and_congr_right; intro _
  let v := env (env (env ![w,n,x] p) g) f
  have e₁ : v ∘ ![some none,box (2 : Fin 3),some (some none)] = ![g,x,p] := by funext i; fin_cases i <;> rfl
  have e₂ : v ∘ ![none,box (1 : Fin 3),some (some none)] = ![f,n,p] := by funext i; fin_cases i <;> rfl
  rw [e₁,e₂]; exact and_congr_right' (bBijects.choose_spec _)

theorem index_iff {α : Ordinal.{u}} {x : ZFSet.{u}} (hx : x ∈ level α) (n : ℕ) :
    (∃ w ∈ level α, matrix.{u}.eval ![w,natCode n,x]) ↔ indexes n x := by
  constructor
  · rintro ⟨w,hw,h⟩
    obtain ⟨p,_,g,hg,f,_,mat,b⟩ := (eval_matrix _ _ _).1 h
    exact ⟨p,(CanonicalOrder.predecessors_iff hx).1 ⟨g,level_transitive α _ hw hg,mat⟩,
      ⟨(natEquiv n).trans (equiv_of_bijects b).some⟩⟩
  · rintro ⟨p,hp,⟨e⟩⟩
    obtain ⟨q,hq,hp'⟩ := CanonicalOrder.predecessors_mem hx
    obtain rfl := CanonicalOrder.predecessors_unique hp hp'
    obtain ⟨g,hg,mat⟩ := (CanonicalOrder.predecessors_iff hx).2 hp
    obtain ⟨f,hf,b⟩ := exists_bijects hq e
    let v : Fin 3 → ZFSet.{u} := ![p,g,f]
    have hv : ZFSet.range v ∈ level α := Satisfaction.range_fin_mem (level_closed _) ⟨x,hx⟩ v (fun i => by fin_cases i <;> assumption)
    have mem (i : Fin 3) : v i ∈ ZFSet.range v := ZFSet.mem_range.2 ⟨i,rfl⟩
    exact ⟨_,hv,(eval_matrix _ _ _).2 ⟨p,mem 0,g,mem 1,f,mem 2,mat,b⟩⟩

end FiniteIndex
end
end Square.Jensen
