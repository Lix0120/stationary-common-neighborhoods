import StationaryPH.Square.OrdinalHull

namespace Square.Jensen
open Set Function
open Projection (add)
universe u
noncomputable section
namespace SigmaDef

/-- Totalize a Σ₁ graph over a set s. If s contains a value and a witness,
use the given graph. Otherwise use the empty set. -/
def limited {ι : Type} (φ : PredicateDelta (Option (Option ι))) (s : ι) : PredicateDelta (Option ι) :=
  let ok := PredicateDelta.ex (some s) φ
  let old : Option ι → Option (Option ι) := Option.map some
  let test := PredicateDelta.ex (some s) ((PredicateDelta.ex (some (some s)) (φ.map (Option.map old))))
  let member := (PredicateDelta.pure (Delta.mem none (some s))).conj ok
  let fallback := (PredicateDelta.pure (Delta.all none (.mem none none))).conj test.neg
  (member.neg.conj fallback.neg).neg

theorem eval_limited {ι : Type} (φ : PredicateDelta (Option (Option ι))) (s : ι)
    (A : Set ZFSet.{u}) (v : ι → ZFSet.{u}) (y : ZFSet.{u}) :
    (limited φ s).eval A (env v y) ↔
      (y ∈ v s ∧ ∃ t ∈ v s, φ.eval A (env (env v y) t)) ∨
      (y = ∅ ∧ ¬∃ z ∈ v s, ∃ t ∈ v s, φ.eval A (env (env v z) t)) := by
  have eq (z t : ZFSet.{u}) : env (env (env v y) z) t ∘ Option.map (Option.map some) = env (env v z) t := by
    funext i; rcases i with _|(_|i) <;> rfl
  have empty : (∀ x ∈ y, x ∈ x) ↔ y = ∅ := by
    refine ⟨fun h => ZFSet.ext fun x => ⟨fun hx => (ZFSet.mem_irrefl x (h x hx)).elim,fun hx => (ZFSet.not_mem_empty _ hx).elim⟩,?_⟩
    rintro rfl; exact fun x hx => (ZFSet.not_mem_empty _ hx).elim
  simp only [limited,PredicateDelta.eval,PredicateDelta.eval_ex,PredicateDelta.eval_map,Delta.eval,eq,env,Option.elim_some,Option.elim_none]
  change (¬(¬(y ∈ v s ∧ ∃ t ∈ v s, _) ∧ ¬((∀ x ∈ y, x ∈ x) ∧ ¬∃ z ∈ v s, ∃ t ∈ v s, _))) ↔ _
  rw [empty,← not_or,not_not]

end SigmaDef
namespace Skolem

open Extraction.InternalSets (natCode)
open Constructible (ordinal ordinal_isOrdinal ordinal_rank_eq rank_ordinal)
open OrdinalPairs (point code ClosedAt)
open private succ_ordinal from StationaryPH.Square.JensenHeight
open scoped Ordinal

private theorem finiteOrdinal (n : ℕ) : ordinal (n : Ordinal.{u}) = natCode n := by
  induction n with
  | zero => exact ZFSet.ext fun z => ⟨fun h => by obtain ⟨i,lt,_⟩ := Constructible.mem_ordinal.1 h; exact (Ordinal.not_lt_zero _ lt).elim,fun h => (ZFSet.not_mem_empty _ h).elim⟩
  | succ n ih => rw [Nat.cast_succ,← Order.succ_eq_add_one,succ_ordinal,ih,Extraction.InternalSets.Coding.natCode_succ]

private theorem full_one {α : Ordinal.{u}} (closed : ClosedAt (ω*α)) (y : (level α).toSet) :
    ∃ k : ℕ, ∃ x : (level α).toSet, x.1.IsOrdinal ∧ value ∅ α k x = some y := by
  obtain ⟨k,x,b,hx,h,eb⟩ : y.1 ∈ image ∅ α (ordinals α) := by rw [image_ordinals closed]; exact y.2
  exact ⟨k,x,hx.2,(Subtype.ext eb : b = y) ▸ h⟩

private def boundedGraph : PredicateDelta (Fin 4) :=
  let f : Option (Option (Fin 2)) → Option (Option (Fin 3)) := Option.map (Option.map (fun i => ![(0 : Fin 3),1] i))
  (SigmaDef.limited (matrix.{u}.map f) 2).map (fun j => j.elim 0 Fin.succ)

private theorem eval_boundedGraph (A : Set ZFSet.{u}) (y n x s : ZFSet.{u}) :
    boundedGraph.{u}.eval A ![y,n,x,s] ↔
      (y ∈ s ∧ ∃ d ∈ s, matrix.{u}.eval A (env (env ![n,x] y) d)) ∨
      (y = ∅ ∧ ¬ ∃ z ∈ s, ∃ d ∈ s, matrix.{u}.eval A (env (env ![n,x] z) d)) := by
  rw [boundedGraph,PredicateDelta.eval_map]
  let f (i : Fin 2) := ![(0 : Fin 3),1] i
  have e : ![y,n,x,s] ∘ (fun j : Option (Fin 3) => j.elim 0 Fin.succ) = env ![n,x,s] y := by
    funext j; rcases j with _ | j
    · rfl
    · fin_cases j <;> rfl
  rw [e,SigmaDef.eval_limited]
  have vals : ![n,x,s] ∘ f = ![n,x] := by funext i; fin_cases i <;> rfl
  simp only [PredicateDelta.eval_map,env_comp_map,show (fun i => ![(0 : Fin 3),1] i) = f from rfl,vals]
  rfl

private theorem evalUnique {α : Ordinal.{u}} (n x s : (level α).toSet) :
    ∃! y : (level α).toSet, boundedGraph.{u}.eval ∅ ![y.1,n.1,x.1,s.1] := by
  let H (y : ZFSet.{u}) := y ∈ s.1 ∧ ∃ d ∈ s.1, matrix.{u}.eval ∅ (env (env ![n.1,x.1] y) d)
  have sem (y) : boundedGraph.{u}.eval ∅ ![y,n.1,x.1,s.1] ↔ H y ∨ (y = ∅ ∧ ¬ ∃ z, H z) := eval_boundedGraph _ _ _ _ _
  by_cases yes : ∃ z, H z
  · obtain ⟨b,hb,h⟩ := yes
    let z : (level α).toSet := ⟨b,level_transitive α _ s.2 hb⟩
    have h1 : H z.1 := ⟨hb,h⟩
    refine ⟨z,(sem _).2 (Or.inl h1),?_⟩
    intro y hy
    obtain hh | ⟨_,no⟩ := (sem _).1 hy
    · have uniq := PredicateDelta.uniformize universal.{u} (∅ : Set ZFSet.{u}) α ![n,x]
      have ev : (fun i => ((![n,x] : Fin 2 → (level α).toSet) i).1) = ![n.1,x.1] := by funext i; fin_cases i <;> rfl
      rw [ev] at uniq
      have get (v : (level α).toSet) (p : H v.1) : ∃ d : (level α).toSet, matrix.{u}.eval ∅ (env (env ![n.1,x.1] v.1) d.1) := by
        obtain ⟨_,d,hd,e⟩ := p; exact ⟨⟨d,level_transitive α _ s.2 hd⟩,e⟩
      exact (uniq.2 ⟨y,uniq.1 y (get y hh)⟩).unique (get y hh) (get z h1)
    · exact (no ⟨z.1,h1⟩).elim
  · have h0 : ∅ ∈ level α := Expression.natCode_mem_closed (level_closed _) ⟨x.1,x.2⟩ 0
    refine ⟨⟨∅,h0⟩,(sem _).2 (Or.inr ⟨rfl,yes⟩),fun y hy => ?_⟩
    exact ((sem _).1 hy).elim (fun h => (yes ⟨y.1,h⟩).elim) (fun e => Subtype.ext e.1)

end Skolem
end
end Square.Jensen
