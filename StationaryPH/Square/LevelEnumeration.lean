import StationaryPH.Square.ParameterizedHull

namespace Square.Jensen
open Set Function Extraction.InternalSets
open Constructible (ordinal rank_ordinal ordinal_isOrdinal ordinal_rank_eq)
open OrdinalPairs (Index ord ord_mem coords Enumeration)
open private Skolem.boundedGraph Skolem.eval_boundedGraph Skolem.evalUnique Skolem.finiteOrdinal from StationaryPH.Square.BoundedEvaluation
open scoped Ordinal
universe u
noncomputable section

/-- A total Σ₁ function over Jα from ωα onto Jα. -/
structure LevelEnumeration (α : Ordinal.{u}) where
  value : Index α → (level α).toSet
  onto : Surjective value
  definable : SigmaAt α (fun v : Fin 2 → (level α).toSet => ∃ i : Index α, (v 0).1 = ord i ∧ v 1 = value i)

namespace OrdinalPairs.Enumeration
variable {α : Ordinal.{u}} {E : Enumeration α} (P : Parameter E)

private def evaluation (i : Index α) (y : (level α).toSet) :=
  let a := E.unpair i
  let b := E.unpair a.2
  Skolem.boundedGraph.{u}.eval ∅ ![y.1,ord a.1,(pairArg b.1 P.param).1,aux b.2.1]

private theorem eval_unique (i : Index α) : ∃! y : (level α).toSet, evaluation P i y :=
  Skolem.evalUnique (α := α) ⟨_,ord_mem (E.unpair i).1⟩ (pairArg (E.unpair (E.unpair i).2).1 P.param)
    ⟨_,auxHistory.state_mem (E.unpair (E.unpair i).2).2.2⟩

private theorem eval_onto (y : (level α).toSet) : ∃ i : Index α, evaluation P i y := by
  obtain ⟨k,t,b,⟨j,ej⟩,e,eb⟩ : y.1 ∈ Skolem.image ∅ α (seed P.param) := by rw [P.image_eq]; exact y.2
  obtain ⟨w,hw⟩ := Skolem.value_eq_some.1 e
  have h0 : 0 < α := by
    apply lt_of_le_of_ne (Ordinal.zero_le _)
    rintro rfl; exact ZFSet.not_mem_empty _ (by simpa only [level_zero] using y.2)
  have cover (z : (level α).toSet) : ∃ ξ < ω*α, z.1 ∈ aux ξ := by
    apply (mem_aux_limit (Ordinal.isLimit_mul_left Ordinal.isLimit_omega0 h0)).1
    rw [aux_omega_mul]; exact z.2
  obtain ⟨a,ha,hb⟩ := cover y
  obtain ⟨c,hc,hd⟩ := cover w
  let δ : Index α := ⟨max a c,max_lt ha hc⟩
  let n : Index α := ⟨k,(ordinal_mem_level _ _).1 (by rw [Skolem.finiteOrdinal]; exact Expression.natCode_mem_closed (level_closed _) ⟨y.1,y.2⟩ k)⟩
  obtain ⟨m,hm⟩ := E.onto (j,δ)
  obtain ⟨i,hi⟩ := E.onto (n,m)
  refine ⟨i,?_⟩
  change Skolem.boundedGraph.eval ∅ ![y.1,ord (E.unpair i).1,(pairArg (E.unpair (E.unpair i).2).1 P.param).1,aux (E.unpair (E.unpair i).2).2.1]
  rw [hi,hm,Skolem.eval_boundedGraph]
  apply Or.inl
  refine ⟨aux_mono (le_max_left a c) hb,w.1,aux_mono (le_max_right a c) hd,?_⟩
  change Skolem.matrix.eval ∅ (env (env ![ordinal (k : Ordinal.{u}),(pairArg j P.param).1] y.1) w.1)
  change (pairArg j P.param).1 = t.1 at ej
  rwa [Skolem.finiteOrdinal,ej,← eb]

set_option maxHeartbeats 800000 in
private theorem eval_definable : SigmaAt α (fun v : Fin 2 → (level α).toSet =>
    ∃ i : Index α, (v 0).1 = ord i ∧ evaluation P i (v 1)) := by
  let V := Fin 2 ⊕ Fin 9
  let a : Fin 2 → V := Sum.inl
  let b : Fin 9 → V := Sum.inr
  let R := (E.definable.map ![a 0,b 4]).conj ((SigmaAt.uniform _ (SigmaDef.pair.{u} (b 4) (b 0) (b 1))).conj
    ((E.definable.map ![b 1,b 5]).conj ((SigmaAt.uniform _ (SigmaDef.pair (b 5) (b 2) (b 3))).conj
    ((SigmaAt.uniform _ (SigmaDef.auxLevel (b 3) (b 6))).conj ((SigmaAt.eqConst (b 7) P.param).conj
    ((SigmaAt.uniform _ (SigmaDef.pair (b 8) (b 2) (b 7))).conj
    (SigmaAt.uniform _ (SigmaDef.ofDelta.{u} (Skolem.boundedGraph.{u}.map ![a 1,b 0,b 8,b 6])))))))))
  apply R.exTuple.congr
  intro v
  constructor
  · rintro ⟨z,⟨i,e0,e4⟩,ez4,⟨j,e1,e5⟩,ez5,⟨_,e6⟩,e7,e8,h⟩
    change (z 4).1 = coords (E.unpair i) at e4
    change (z 4).1 = ZFSet.pair (z 0).1 (z 1).1 at ez4
    change (z 1).1 = ord j at e1
    change (z 5).1 = coords (E.unpair j) at e5
    change (z 5).1 = ZFSet.pair (z 2).1 (z 3).1 at ez5
    change (z 6).1 = aux (z 3).1.rank at e6
    change z 7 = P.param at e7
    change (z 8).1 = ZFSet.pair (z 2).1 (z 7).1 at e8
    obtain ⟨en,em⟩ := ZFSet.pair_inj.1 (ez4.symm.trans e4)
    have ej : j = (E.unpair i).2 := OrdinalPairs.ord_inj α (e1.symm.trans em)
    subst j
    obtain ⟨ex,et⟩ := ZFSet.pair_inj.1 (ez5.symm.trans e5)
    rw [et,rank_ordinal] at e6
    rw [ex,e7] at e8
    have H := (PredicateDelta.eval_map _ _ _ _).1 h
    have eq : (fun j => ((Sum.elim v z) j).1) ∘ ![a 1,b 0,b 8,b 6] = ![(v 1).1,(z 0).1,(z 8).1,(z 6).1] := by
      funext j; fin_cases j <;> rfl
    rw [eq,en,e8,e6] at H
    exact ⟨i,e0,H⟩
  · rintro ⟨i,ei,h⟩
    let q := E.unpair i
    let t := E.unpair q.2
    let O (j : Index α) : (level α).toSet := ⟨ord j,ord_mem j⟩
    let c (p : Index α × Index α) : (level α).toSet := ⟨coords p,OrdinalPairs.coords_mem _⟩
    let u : (level α).toSet := ⟨aux t.2.1,auxHistory.state_mem t.2.2⟩
    let z : Fin 9 → (level α).toSet := ![O q.1,O q.2,O t.1,O t.2,c q,c t,u,P.param,pairArg t.1 P.param]
    refine ⟨z,⟨i,ei,rfl⟩,rfl,⟨q.2,rfl,rfl⟩,rfl,⟨ordinal_isOrdinal _,congrArg aux (rank_ordinal t.2.1).symm⟩,rfl,rfl,?_⟩
    apply (PredicateDelta.eval_map _ _ _ _).2
    have eq : (fun j => ((Sum.elim v z) j).1) ∘ ![a 1,b 0,b 8,b 6] = ![(v 1).1,ord q.1,(pairArg t.1 P.param).1,aux t.2.1] := by
      funext j; fin_cases j <;> rfl
    rw [eq]; exact h

def Parameter.levelEnumeration : LevelEnumeration α where
  value i := (eval_unique P i).choose
  onto y := by
    obtain ⟨i,h⟩ := eval_onto P y
    exact ⟨i,((eval_unique P i).choose_spec.2 y h).symm⟩
  definable := (eval_definable P).congr fun v => exists_congr fun i => and_congr_right' <|
    ⟨fun h => (eval_unique P i).choose_spec.2 (v 1) h,fun e => e ▸ (eval_unique P i).choose_spec.1⟩

end OrdinalPairs.Enumeration

/-- Jensen, Lemma 2.10. For every ordinal α, a total Σ₁ function over Jα
with parameters maps ωα onto Jα. -/
def levelEnumeration (α : Ordinal.{u}) : LevelEnumeration α := by
  classical
  by_cases h : (level α).toSet.Nonempty
  · exact ((OrdinalPairs.enumeration α).parameter h).levelEnumeration
  · let f (i : Index α) : (level α).toSet := False.elim (h ⟨_,ord_mem i⟩)
    refine ⟨f,fun y => (h ⟨y.1,y.2⟩).elim,?_⟩
    exact (SigmaAt.uniform _ (SigmaDef.eq.{u} (0 : Fin 2) 0)).congr fun v => (h ⟨(v 0).1,(v 0).2⟩).elim

namespace LevelEnumeration
variable {α : Ordinal.{u}} (E : LevelEnumeration α)

def graph := ZFSet.range (fun i : Index α => ZFSet.pair (ord i) (E.value i).1)

/-- The enumeration over Jα is a material set in J_(α+1). -/
theorem graph_mem : E.graph ∈ level (Order.succ α) := by
  let V := Unit ⊕ Fin 2
  let b : Fin 2 → V := Sum.inr
  let R := ((SigmaAt.uniform _ (SigmaDef.pair.{u} (Sum.inl () : V) (b 0) (b 1))).conj (E.definable.map b)).exTuple
  apply SigmaAt.mem_succ _ R
  · intro x
    rw [graph,ZFSet.mem_range]
    constructor
    · rintro ⟨i,e⟩
      let z : Fin 2 → (level α).toSet := ![⟨ord i,ord_mem i⟩,E.value i]
      exact ⟨z,e.symm,i,rfl,rfl⟩
    · rintro ⟨z,ep,i,ei,ev⟩
      change x.1 = ZFSet.pair (z 0).1 (z 1).1 at ep
      change (z 0).1 = ord i at ei
      change z 1 = E.value i at ev
      exact ⟨i,(congrArg₂ ZFSet.pair ei.symm (congrArg Subtype.val ev).symm).trans ep.symm⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hx
    exact Closed.pairCode (level_closed α) (ord_mem _) (E.value i).2

theorem apply_graph (i : Index α) : valueAt E.graph (ord i) = (E.value i).1 := valueAt_graph (OrdinalPairs.ord_inj α) i

end LevelEnumeration
end
end Square.Jensen
