import StationaryPH.Square.OrdinalPairs

namespace Square.Jensen.OrdinalPairs
open Set Function Forcing.SetFormula.OrdinalPairing
open Constructible (ordinal mem_ordinal rank_ordinal)
open Auxiliary (part part_pair)
open RudHistory (field eval_field)
open private FiniteClosure.bOr FiniteClosure.dom FiniteClosure.eval_dom from StationaryPH.Square.OrderFormula
open private succ_ordinal from StationaryPH.Square.JensenHeight
universe u
noncomputable section

def code (p : Pair.{u}) : ZFSet.{u} := ZFSet.pair (ordinal p.1) (ordinal p.2)

theorem code_injective : Injective code.{u} := by
  intro a b e
  obtain ⟨h,k⟩ := ZFSet.pair_inj.1 e
  exact Prod.ext (by simpa only [rank_ordinal] using congrArg ZFSet.rank h) (by simpa only [rank_ordinal] using congrArg ZFSet.rank k)

private def beforeCode (p q : ZFSet.{u}) : Prop :=
  let a := part false p; let b := part true p; let c := part false q; let d := part true q
  a ∪ b ∈ c ∪ d ∨ a ∪ b = c ∪ d ∧ (a ∈ c ∨ a = c ∧ b ∈ d)

private theorem ordinal_union (a b : Ordinal.{u}) : ordinal a ∪ ordinal b = ordinal (max a b) := by
  apply ZFSet.ext; intro z
  rw [ZFSet.mem_union,mem_ordinal,mem_ordinal,mem_ordinal]
  constructor
  · rintro (⟨i,hi,e⟩ | ⟨i,hi,e⟩)
    exacts [⟨i,hi.trans_le (le_max_left _ _),e⟩,⟨i,hi.trans_le (le_max_right _ _),e⟩]
  · rintro ⟨i,hi,e⟩
    exact (lt_max_iff.1 hi).elim (fun h => Or.inl ⟨i,h,e⟩) (fun h => Or.inr ⟨i,h,e⟩)

private theorem before_code (p q : Pair.{u}) : beforeCode (code p) (code q) ↔ Before p q := by
  have inj : Injective ordinal.{u} := fun _ _ h => by simpa only [rank_ordinal] using congrArg ZFSet.rank h
  have mem (a b : Ordinal.{u}) : ordinal a ∈ ordinal b ↔ a < b := by
    rw [mem_ordinal]; exact ⟨fun ⟨i,h,e⟩ => inj e ▸ h,fun h => ⟨a,h,rfl⟩⟩
  simp only [beforeCode,code,part_pair,Bool.false_eq_true,if_false,if_true,ordinal_union,mem,inj.eq_iff,before_iff]

private def join {ι : Type} (a b : Term ι) := (Term.pair a b).sUnion

private theorem eval_join {ι : Type} (a b : Term ι) (v : ι → ZFSet.{u}) :
    (join a b).eval v = a.eval v ∪ b.eval v := by
  apply ZFSet.ext; intro z; simp only [join,Term.eval_sUnion,Term.eval,ZFSet.mem_sUnion,ZFSet.mem_pair,ZFSet.mem_union]
  exact ⟨fun ⟨_,e,h⟩ => e.elim (fun e => Or.inl (e ▸ h)) (fun e => Or.inr (e ▸ h)),
    fun h => h.elim (fun ha => ⟨_,Or.inl rfl,ha⟩) (fun hb => ⟨_,Or.inr rfl,hb⟩)⟩

private theorem boundedBefore : Bounded (fun v : Fin 2 → ZFSet.{u} => beforeCode (v 0) (v 1)) := by
  let a := field false (Term.var (0 : Fin 2)); let b := field true (Term.var (0 : Fin 2))
  let c := field false (Term.var (1 : Fin 2)); let d := field true (Term.var (1 : Fin 2))
  let m := join a b; let n := join c d
  apply (FiniteClosure.bOr (simple_mem m.simple n.simple) ((simple_eq m.simple n.simple).conj
    (FiniteClosure.bOr (simple_mem a.simple c.simple) ((simple_eq a.simple c.simple).conj (simple_mem b.simple d.simple))))).congr
  intro v; simp only [beforeCode,m,n,eval_join,a,b,c,d,eval_field,Term.eval]

private def square {ι : Type} (t : Term ι) := Term.union t (t.lift.image (Term.bound.lift.orderedPair Term.bound))

private theorem mem_square {ι : Type} (t : Term ι) (v : ι → ZFSet.{u}) (z : ZFSet.{u}) :
    z ∈ (square t).eval v ↔ ∃ a ∈ t.eval v, ∃ b ∈ t.eval v, ZFSet.pair a b = z := by
  simp only [square,Term.mem_eval_union,Term.eval_image,ZFSet.mem_range,Term.eval_orderedPair,Term.eval_lift]
  constructor
  · rintro ⟨a,ha,b,e⟩; exact ⟨a,ha,b.1,by simpa only [Term.eval_lift] using b.2,e⟩
  · rintro ⟨a,ha,b,hb,e⟩; exact ⟨a,ha,⟨b,by simpa only [Term.eval_lift] using hb⟩,e⟩

private def prior : Term (Fin 2) :=
  let j := field false (Term.var (none : Option (Fin 2)))
  let t := field true (Term.var (none : Option (Fin 2)))
  let b := Term.var (some (1 : Fin 2))
  .union (.var 0) (.union (b.one.inter (j.testMem b)) t.lift.singleton)

private theorem mem_prior (g a x : ZFSet.{u}) :
    x ∈ prior.eval ![g,a] ↔ ∃ p ∈ g, part false p ∈ a ∧ part true p = x := by
  simp only [prior,Term.mem_eval_union,Term.mem_inter,Term.eval_one,ZFSet.mem_singleton,Term.eval_singleton,Term.eval_lift]
  change (∃ p ∈ g, ∃ y, (y = ∅ ∧ y ∈ ((field false Term.bound).testMem (Term.var (some (1 : Fin 2)))).eval (env ![g,a] p)) ∧
    x = (field true Term.bound).eval (env ![g,a] p)) ↔ _
  have sem (p : ZFSet.{u}) : ∅ ∈ ((field false Term.bound).testMem (Term.var (some (1 : Fin 2)))).eval (env ![g,a] p) ↔ part false p ∈ a := by
    apply (Term.mem_testMem _ _ _).trans
    rw [eval_field]; rfl
  have field' (p : ZFSet.{u}) : (field true Term.bound).eval (env ![g,a] p) = part true p := eval_field _ _ _
  constructor
  · rintro ⟨p,hp,_,⟨rfl,h⟩,e⟩
    exact ⟨p,hp,(sem p).1 h,((field' p).symm.trans e.symm)⟩
  · rintro ⟨p,hp,h,e⟩
    exact ⟨p,hp,∅,⟨rfl,(sem p).2 h⟩,e.symm.trans (field' p).symm⟩

private def candidates : Term (Fin 2) := .diff (square (FiniteClosure.dom (.var 1))) prior

private def first : Term (Fin 1) :=
  (Term.var 0).separate (Delta.all (some (0 : Fin 1))
    ((boundedBefore.{u}.choose.map ![none,some none]).neg))

private theorem mem_first (s z : ZFSet.{u}) :
    z ∈ first.{u}.eval ![s] ↔ z ∈ s ∧ ∀ t ∈ s, ¬ beforeCode t z := by
  rw [first,Term.mem_separate]
  apply and_congr_right'; apply forall_congr'; intro t; apply forall_congr'; intro _
  apply not_congr
  rw [Delta.eval_map]
  exact boundedBefore.choose_spec _

private def nextTerm := (first.{u}.substitute (fun _ => candidates)).sUnion

/-- Gödel's enumeration is given by a rudimentary recursion on its earlier rows. -/
def history : RudHistory.{u} where
  state ξ := code (point ξ)
  term := nextTerm.{u}
  recovers {θ} {g} dom eq := by
    let S := candidates.eval ![g,ordinal θ]
    have hS (z : ZFSet.{u}) : z ∈ S ↔ ∃ p : Pair.{u}, code p = z ∧ max p.1 p.2 ≤ θ ∧ ∀ i < θ, point i ≠ p := by
      change z ∈ (square (FiniteClosure.dom (Term.var (1 : Fin 2)))).eval ![g,ordinal θ] \ prior.eval ![g,ordinal θ] ↔ _
      rw [ZFSet.mem_diff,mem_square,FiniteClosure.eval_dom]
      change (∃ a ∈ Insert.insert (ordinal θ) (ordinal θ), ∃ b ∈ Insert.insert (ordinal θ) (ordinal θ), ZFSet.pair a b = z) ∧ _ ↔ _
      rw [← succ_ordinal]
      have hp (p : Pair.{u}) : code p ∈ prior.eval ![g,ordinal θ] ↔ ∃ i < θ, point i = p := by
        rw [mem_prior]
        constructor
        · rintro ⟨v,hv,hj,ev⟩
          obtain ⟨i,hi,ei⟩ := mem_ordinal.1 hj
          exact ⟨i,hi,code_injective ((eq i hi v hv ei.symm).symm.trans ev)⟩
        · rintro ⟨i,hi,rfl⟩
          obtain ⟨v,hv,ev⟩ := dom i hi
          exact ⟨v,hv,ev ▸ mem_ordinal.2 ⟨i,hi,rfl⟩,eq i hi v hv ev⟩
      constructor
      · rintro ⟨⟨a,ha,b,hb,rfl⟩,no⟩
        obtain ⟨i,hi,rfl⟩ := mem_ordinal.1 ha
        obtain ⟨j,hj,rfl⟩ := mem_ordinal.1 hb
        exact ⟨(i,j),rfl,max_le (Order.lt_succ_iff.1 hi) (Order.lt_succ_iff.1 hj),
          fun k hk e => no ((hp _).2 ⟨k,hk,e⟩)⟩
      · rintro ⟨p,rfl,le,hs⟩
        exact ⟨⟨_,mem_ordinal.2 ⟨p.1,Order.lt_succ_iff.2 ((le_max_left _ _).trans le),rfl⟩,
          _,mem_ordinal.2 ⟨p.2,Order.lt_succ_iff.2 ((le_max_right _ _).trans le),rfl⟩,rfl⟩,
          fun h => (hp p).1 h |>.elim fun i hi => hs i hi.1 hi.2⟩
    have eqs : first.{u}.eval ![S] = {code (point θ)} := by
      apply ZFSet.ext; intro z; rw [mem_first,ZFSet.mem_singleton]
      constructor
      · rintro ⟨hz,minimal⟩
        obtain ⟨p,rfl,_,no⟩ := (hS z).1 hz
        rcases trichotomous_of Before p (point θ) with h | e | h
        · obtain ⟨i,hi,ei⟩ := before_point.1 h; exact (no i hi ei).elim
        · exact congrArg code e
        · exact (minimal _ ((hS _).2 ⟨_,rfl,bound θ,fun i hi => distinct hi⟩) ((before_code _ _).2 h)).elim
      · rintro rfl
        refine ⟨(hS _).2 ⟨_,rfl,bound θ,fun i hi => distinct hi⟩,?_⟩
        rintro t ht h
        obtain ⟨p,rfl,_,no⟩ := (hS _).1 ht
        obtain ⟨i,hi,e⟩ := before_point.1 ((before_code _ _).1 h)
        exact no i hi e
    rw [nextTerm,Term.eval_sUnion,Term.eval_substitute]
    have e : (fun _ : Fin 1 => candidates.eval ![g,ordinal θ]) = ![S] := by funext i; fin_cases i; rfl
    rw [e,eqs,ZFSet.sUnion_singleton]

end
end Square.Jensen.OrdinalPairs
