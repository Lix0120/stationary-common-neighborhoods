import StationaryPH.Square.LocalSigma

namespace Square.Jensen.OrdinalPairs
open Set Function
open Constructible (ordinal ordinal_isOrdinal ordinal_rank_eq rank_ordinal)
open Auxiliary (part part_pair)
open RudHistory (field eval_field)
open scoped Ordinal
universe u
noncomputable section

abbrev Index (α : Ordinal.{u}) := Iio (ω*α)
def ord (i : Index α) := ordinal i.1
def coords (p : Index α × Index α) := code (p.1.1,p.2.1)

theorem ord_inj (α : Ordinal.{u}) : Injective (ord (α := α)) := fun _ _ e =>
  Subtype.ext (by simpa only [ord,rank_ordinal] using congrArg ZFSet.rank e)

theorem coords_inj (α : Ordinal.{u}) : Injective (coords (α := α)) := by
  intro x y e
  obtain ⟨h,k⟩ := ZFSet.pair_inj.1 e
  exact Prod.ext (ord_inj α h) (ord_inj α k)

theorem ord_mem (i : Index α) : ord i ∈ level α := (ordinal_mem_level _ _).2 i.2

theorem coords_mem (p : Index α × Index α) : coords p ∈ level α :=
  Closed.pairCode (level_closed α) (ord_mem p.1) (ord_mem p.2)

/-- A Σ₁ surjection from ωα to its square, allowing parameters in Jα. -/
structure Enumeration (α : Ordinal.{u}) where
  unpair : Index α → Index α × Index α
  onto : Surjective unpair
  definable : SigmaAt α (fun v : Fin 2 → (level α).toSet =>
    ∃ i : Index α, (v 0).1 = ord i ∧ (v 1).1 = coords (unpair i))

namespace Enumeration

def ofClosed (α : Ordinal.{u}) (closed : ClosedAt (ω*α)) : Enumeration α where
  unpair i := (⟨(point i.1).1,((le_max_left _ _).trans (bound i.1)).trans_lt i.2⟩,
    ⟨(point i.1).2,((le_max_right _ _).trans (bound i.1)).trans_lt i.2⟩)
  onto p := by
    obtain ⟨i,hi,e⟩ := closed (p.1.1,p.2.1) (max_lt p.1.2 p.2.2)
    exact ⟨⟨i,hi⟩,Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))⟩
  definable := by
    apply (SigmaAt.uniform _ (SigmaDef.ordinalPair.{u} (0 : Fin 2) 1)).congr
    intro v
    constructor
    · rintro ⟨o,e⟩
      have h : (v 0).1.rank < ω*α := (ordinal_mem_level _ _).1 (by rw [ordinal_rank_eq o]; exact (v 0).2)
      exact ⟨⟨(v 0).1.rank,h⟩,(ordinal_rank_eq o).symm,e⟩
    · rintro ⟨i,e,h⟩
      rw [e,ord,rank_ordinal]; exact ⟨ordinal_isOrdinal _,h⟩

variable {α : Ordinal.{u}} (E : Enumeration α)

def materialGraph := ZFSet.range (fun i : Index α => ZFSet.pair (ord i) (coords (E.unpair i)))

theorem graph_mem : E.materialGraph ∈ level (Order.succ α) := by
  let V := Unit ⊕ Fin 2
  let t : V := Sum.inl ()
  let a : Fin 2 → V := Sum.inr
  let R := ((SigmaAt.uniform _ (SigmaDef.pair.{u} t (a 0) (a 1))).conj (E.definable.map a)).exTuple
  apply SigmaAt.mem_succ _ R
  · intro x
    rw [materialGraph,ZFSet.mem_range]
    constructor
    · rintro ⟨i,e⟩
      let p : Fin 2 → (level α).toSet := ![⟨ord i,ord_mem i⟩,⟨coords (E.unpair i),coords_mem _⟩]
      exact ⟨p,e.symm,i,rfl,rfl⟩
    · rintro ⟨v,ep,i,ei,ef⟩
      change x.1 = ZFSet.pair (v 0).1 (v 1).1 at ep
      change (v 0).1 = ord i at ei
      change (v 1).1 = coords (E.unpair i) at ef
      exact ⟨i,(congrArg₂ ZFSet.pair ei.symm ef.symm).trans ep.symm⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hx
    exact Closed.pairCode (level_closed α) (ord_mem i) (coords_mem _)

private noncomputable def least (p : Index α × Index α) : Index α :=
  (IsWellFounded.wf (r := (· < ·))).min {j : Index α | E.unpair j = p} (E.onto p)

private theorem least_spec (p : Index α × Index α) :
    E.unpair (E.least p) = p ∧ ∀ j : Index α, E.unpair j = p → ¬ j < E.least p := by
  let W := (IsWellFounded.wf (r := (· < ·)) : WellFounded ((· < ·) : Index α → Index α → Prop))
  exact ⟨W.min_mem _ (E.onto p),fun j hj => W.not_lt_min _ (E.onto p) hj⟩

private def minTerm : Term (Fin 1) :=
  let a := field false (Term.var (some (none : Option (Fin 1))))
  let b := field true (Term.var (some (none : Option (Fin 1))))
  let c := field false (Term.var (none : Option (Option (Fin 1))))
  let d := field true (Term.var (none : Option (Option (Fin 1))))
  let equal := simple_eq.{u} b.simple d.simple
  let lower := simple_mem.{u} c.simple a.simple
  let φ := Delta.all (some (0 : Fin 1)) (equal.imp lower.neg).choose
  ((Term.var 0).separate φ).image ((field true Term.bound).orderedPair (field false Term.bound))

private theorem mem_minTerm (G z : ZFSet.{u}) : z ∈ minTerm.{u}.eval ![G] ↔
    ∃ p ∈ G, (∀ q ∈ G, part true p = part true q → part false q ∉ part false p) ∧
      ZFSet.pair (part true p) (part false p) = z := by
  let T := (Term.var 0).separate (Delta.all (some (0 : Fin 1))
    (((simple_eq.{u} (field true (Term.var (some (none : Option (Fin 1))))).simple
      (field true (Term.var (none : Option (Option (Fin 1))))).simple).imp
    (simple_mem.{u} (field false (Term.var (none : Option (Option (Fin 1))))).simple
      (field false (Term.var (some (none : Option (Fin 1))))).simple).neg).choose))
  have hT (p : ZFSet.{u}) : p ∈ T.eval ![G] ↔ p ∈ G ∧ ∀ q ∈ G, part true p = part true q → part false q ∉ part false p := by
    dsimp only [T]; rw [Term.mem_separate]; apply and_congr_right'; apply forall_congr'; intro q; apply forall_congr'; intro _
    apply (Bounded.imp _ _).choose_spec _ |>.trans
    · simp only [eval_field,Term.eval,env,Option.elim_some,Option.elim_none]
    · exact simple_eq (field true (Term.var (some (none : Option (Fin 1))))).simple (field true (Term.var (none : Option (Option (Fin 1))))).simple
    · exact (simple_mem (field false (Term.var (none : Option (Option (Fin 1))))).simple (field false (Term.var (some (none : Option (Fin 1))))).simple).neg
  change z ∈ (T.image _).eval ![G] ↔ _
  rw [Term.eval_image,ZFSet.mem_range]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p.1,((hT _).1 p.2).1,((hT _).1 p.2).2,by simpa only [Term.eval_orderedPair,eval_field] using h⟩
  · rintro ⟨p,hp,hq,e⟩
    exact ⟨⟨p,(hT _).2 ⟨hp,hq⟩⟩,by simpa only [Term.eval_orderedPair,eval_field] using e⟩

private theorem ord_mem_ord (i j : Index α) : ord i ∈ ord j ↔ i < j := by
  rw [ord,ord,Constructible.mem_ordinal]
  refine ⟨?_,fun h => ⟨i.1,h,rfl⟩⟩
  rintro ⟨a,h,e⟩
  have eq : a = i.1 := by simpa only [rank_ordinal] using congrArg ZFSet.rank e
  change i.1 < j.1
  rwa [← eq]

include E in
/-- The graph of a right inverse on (ωα)² is in J_(α+1). -/
theorem inverse_mem : ∃ g : Index α × Index α → Index α, Injective g ∧
    ZFSet.range (fun p => ZFSet.pair (coords p) (ord (g p))) ∈ level (Order.succ α) := by
  have eq : minTerm.{u}.eval ![E.materialGraph] = ZFSet.range (fun p => ZFSet.pair (coords p) (ord (E.least p))) := by
    apply ZFSet.ext; intro z; rw [mem_minTerm,ZFSet.mem_range]
    constructor
    · rintro ⟨v,hv,least,e⟩
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hv
      simp only [part_pair] at least e
      let p := E.unpair i
      have hle : ¬ E.least p < i := by
        intro h
        have B := least (ZFSet.pair (ord (E.least p)) (coords (E.unpair (E.least p)))) (ZFSet.mem_range.2 ⟨E.least p,rfl⟩)
        simp only [part_pair] at B
        exact B (congrArg coords (E.least_spec p).1.symm) ((ord_mem_ord _ _).2 h)
      have ei : E.least p = i := le_antisymm (le_of_not_gt ((E.least_spec p).2 i rfl)) (le_of_not_gt hle)
      refine ⟨p,?_⟩
      change ZFSet.pair (coords p) (ord (E.least p)) = z
      rw [ei]; exact e
    · rintro ⟨p,rfl⟩
      let i := E.least p
      refine ⟨ZFSet.pair (ord i) (coords (E.unpair i)),ZFSet.mem_range.2 ⟨i,rfl⟩,?_,?_⟩
      · rintro _ hv; obtain ⟨j,rfl⟩ := ZFSet.mem_range.1 hv
        simp only [part_pair]; intro e
        exact fun h => (E.least_spec p).2 j ((coords_inj α e).symm.trans (E.least_spec p).1) ((ord_mem_ord _ _).1 h)
      · simp only [part_pair]; exact congrArg (fun t => ZFSet.pair (coords t) (ord i)) (E.least_spec p).1
  refine ⟨E.least,fun x y e => (E.least_spec x).1.symm.trans ((congrArg E.unpair e).trans (E.least_spec y).1),?_⟩
  exact eq ▸ Closed.term (level_closed _) minTerm ![E.materialGraph] (fun i => by fin_cases i; exact E.graph_mem)

end Enumeration
end
end Square.Jensen.OrdinalPairs
