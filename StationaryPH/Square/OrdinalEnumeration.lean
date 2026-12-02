import StationaryPH.Square.BoundedEvaluation

namespace Square.Jensen.Skolem
open Set Function
open OrdinalPairs (point code ClosedAt)
open Constructible (ordinal ordinal_isOrdinal ordinal_rank_eq rank_ordinal)
open Extraction.InternalSets (natCode)
open private boundedGraph eval_boundedGraph evalUnique full_one finiteOrdinal from StationaryPH.Square.BoundedEvaluation
open scoped Ordinal
universe u
noncomputable section

/-- Decode two ordinal pairs. Their three entries give the Skolem index,
the ordinal argument and the bound on the evaluation witness. -/
def enumerationGraph : SigmaDef.Pred.{u} (Fin 2) := fun _ A v =>
  let i := (v 0).1.rank
  let a := point i
  let b := point a.2
  (v 0).1.IsOrdinal ∧ boundedGraph.{u}.eval A ![(v 1).1,ordinal a.1,ordinal b.1,aux b.2]

theorem enumerationDef : SigmaDef enumerationGraph.{u} := by
  let I := Fin 2 ⊕ Fin 7
  let a : Fin 2 → I := Sum.inl
  let b : Fin 7 → I := Sum.inr
  let D := (SigmaDef.ordinalPair.{u} (a 0) (b 4)).conj ((SigmaDef.pair (b 4) (b 0) (b 1)).conj
    ((SigmaDef.ordinalPair (b 1) (b 5)).conj ((SigmaDef.pair (b 5) (b 2) (b 3)).conj
    ((SigmaDef.auxLevel (b 3) (b 6)).conj (SigmaDef.ofDelta (boundedGraph.{u}.map ![a 1,b 0,b 2,b 6]))))))
  apply D.exTuple.congr
  intro α A v
  let ξ := (v 0).1.rank
  let p := point ξ
  let q := point p.2
  constructor
  · rintro ⟨f,⟨hord,ep⟩,ecp,⟨_,eq⟩,ecq,⟨_,es⟩,hy⟩
    change (f 4).1 = code p at ep
    change (f 4).1 = ZFSet.pair (f 0).1 (f 1).1 at ecp
    change (f 5).1 = code (point (f 1).1.rank) at eq
    change (f 5).1 = ZFSet.pair (f 2).1 (f 3).1 at ecq
    change (f 6).1 = aux (f 3).1.rank at es
    obtain ⟨e0,e1⟩ := ZFSet.pair_inj.1 (ecp.symm.trans ep)
    rw [e1,rank_ordinal] at eq
    obtain ⟨e2,e3⟩ := ZFSet.pair_inj.1 (ecq.symm.trans eq)
    rw [e3,rank_ordinal] at es
    have E := (PredicateDelta.eval_map _ _ _ _).1 hy
    have ev : (fun j => ((Sum.elim v f) j).1) ∘ ![a 1,b 0,b 2,b 6] = ![(v 1).1,(f 0).1,(f 2).1,(f 6).1] := by
      funext i; fin_cases i <;> rfl
    rw [ev,e0,e2,es] at E
    exact ⟨hord,E⟩
  · rintro ⟨ho,hy⟩
    have lt : ξ < ω*α := (ordinal_mem_level _ _).1 (by rw [show ordinal ξ = (v 0).1 from ordinal_rank_eq ho]; exact (v 0).2)
    have bnd (i : Ordinal.{u}) (h : i < ω*α) : (point i).1 < ω*α ∧ (point i).2 < ω*α :=
      ⟨((le_max_left _ _).trans (OrdinalPairs.bound i)).trans_lt h,((le_max_right _ _).trans (OrdinalPairs.bound i)).trans_lt h⟩
    let O (i : Ordinal.{u}) (h : i < ω*α) : (level α).toSet := ⟨ordinal i,(ordinal_mem_level _ _).2 h⟩
    let n := O p.1 (bnd ξ lt).1; let m := O p.2 (bnd ξ lt).2
    let x := O q.1 (bnd p.2 (bnd ξ lt).2).1; let η := O q.2 (bnd p.2 (bnd ξ lt).2).2
    let s : (level α).toSet := ⟨aux q.2,auxHistory.state_mem (bnd p.2 (bnd ξ lt).2).2⟩
    let pc : (level α).toSet := ⟨code p,OrdinalPairs.history.state_mem lt⟩
    let qc : (level α).toSet := ⟨code q,OrdinalPairs.history.state_mem (bnd ξ lt).2⟩
    let f : Fin 7 → (level α).toSet := ![n,m,x,η,pc,qc,s]
    refine ⟨f,⟨ho,rfl⟩,rfl,⟨ordinal_isOrdinal _,?_⟩,rfl,⟨ordinal_isOrdinal _,?_⟩,?_⟩
    · exact congrArg (fun k => code (point k)) (rank_ordinal _).symm
    · exact congrArg aux (rank_ordinal _).symm
    · apply (PredicateDelta.eval_map _ _ _ _).2
      have ev : (fun j => ((Sum.elim v f) j).1) ∘ ![a 1,b 0,b 2,b 6] = ![(v 1).1,ordinal p.1,ordinal q.1,aux q.2] := by
        funext i; fin_cases i <;> rfl
      rw [ev]; exact hy

private theorem scope {α : Ordinal.{u}} (ξ : Ordinal.{u}) (hi : ξ < ω*α) :
    ordinal (point ξ).1 ∈ level α ∧ ordinal (point (point ξ).2).1 ∈ level α ∧ aux (point (point ξ).2).2 ∈ level α := by
  have h1 := (OrdinalPairs.bound ξ).trans_lt hi
  have h2 := (OrdinalPairs.bound (point ξ).2).trans_lt ((le_max_right _ _).trans_lt h1)
  exact ⟨(ordinal_mem_level _ _).2 ((le_max_left _ _).trans_lt h1),
    (ordinal_mem_level _ _).2 ((le_max_left _ _).trans_lt h2),auxHistory.state_mem ((le_max_right _ _).trans_lt h2)⟩

theorem enumeration_total (α : Ordinal.{u}) (x : (level α).toSet) (h : x.1.IsOrdinal) :
    ∃! y : (level α).toSet, enumerationGraph α ∅ ![x,y] := by
  have lt : x.1.rank < ω*α := (ordinal_mem_level _ _).1 (by rw [ordinal_rank_eq h]; exact x.2)
  obtain ⟨hn,ha,hs⟩ := scope x.1.rank lt
  obtain ⟨y,hy,unique⟩ := evalUnique (α := α) ⟨_,hn⟩ ⟨_,ha⟩ ⟨_,hs⟩
  exact ⟨y,⟨h,hy⟩,fun z hz => unique z hz.2⟩

/-- Jensen, Lemma 2.10, for levels with pairing-closed ordinal height. The
same parameter-free Σ₁ formula gives a total surjection ωα → Jα. -/
theorem enumeration_onto {α : Ordinal.{u}} (closed : ClosedAt (ω*α)) (y : (level α).toSet) :
    ∃ x : (level α).toSet, enumerationGraph α ∅ ![x,y] := by
  obtain ⟨k,x,hx,hk⟩ := full_one closed y
  obtain ⟨d,hd⟩ := value_eq_some.1 hk
  have pos : 0 < α := by
    apply lt_of_le_of_ne (Ordinal.zero_le _)
    rintro rfl
    exact ZFSet.not_mem_empty y.1 (by simpa only [level_zero] using y.2)
  have cover (v : (level α).toSet) : ∃ i < ω*α, v.1 ∈ aux i := by
    exact (mem_aux_limit (Ordinal.isLimit_mul_left Ordinal.isLimit_omega0 pos)).1 (by rw [aux_omega_mul]; exact v.2)
  obtain ⟨i,hi,hiy⟩ := cover y
  obtain ⟨j,hj,hjd⟩ := cover d
  let η := max i j
  have xlt : x.1.rank < ω*α := (ordinal_mem_level _ _).1 (by rw [ordinal_rank_eq hx]; exact x.2)
  obtain ⟨m,hm,em⟩ := closed (x.1.rank,η) (max_lt xlt (max_lt hi hj))
  have klt : (k : Ordinal.{u}) < ω*α := (ordinal_mem_level _ _).1 (by
    rw [finiteOrdinal]; exact Expression.natCode_mem_closed (level_closed _) ⟨x.1,x.2⟩ k)
  obtain ⟨n,hn,en⟩ := closed ((k : Ordinal.{u}),m) (max_lt klt hm)
  refine ⟨⟨ordinal n,(ordinal_mem_level _ _).2 hn⟩,ordinal_isOrdinal _,?_⟩
  change boundedGraph.eval ∅ ![y.1,ordinal (point (ordinal n).rank).1,ordinal (point (point (ordinal n).rank).2).1,
    aux (point (point (ordinal n).rank).2).2]
  simp only [rank_ordinal,en,em,finiteOrdinal,ordinal_rank_eq hx]
  apply (eval_boundedGraph _ _ _ _ _).2
  exact Or.inl ⟨aux_mono (le_max_left i j) hiy,d.1,aux_mono (le_max_right i j) hjd,hd⟩

end
end Square.Jensen.Skolem
