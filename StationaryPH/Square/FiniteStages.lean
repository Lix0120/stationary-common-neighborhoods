import StationaryPH.Square.InitialSegments
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
namespace Square.Jensen
open Set
open scoped Ordinal
universe u
noncomputable section

/-- Each finite auxiliary stage is a finite set. -/
theorem finite_aux_nat (n : ℕ) : (aux (n : Ordinal.{u})).toSet.Finite := by
  induction n with
  | zero => simpa only [Nat.cast_zero,aux_zero,ZFSet.toSet_empty] using (finite_empty : (∅ : Set ZFSet.{u}).Finite)
  | succ n ih =>
    let a := aux (n : Ordinal.{u})
    have hbase : (FiniteClosure.Base a).Finite := by
      have e : (FiniteClosure.Base a) = Set.insert a a.toSet := Set.ext fun _ => ZFSet.mem_insert_iff
      rw [e]
      exact ih.insert a
    letI : Fintype (FiniteClosure.Base a) := hbase.fintype
    let f (t : FiniteClosure.Code a) : (FiniteClosure.step a).toSet := ⟨FiniteClosure.decode t,FiniteClosure.exists_code.2 ⟨t,rfl⟩⟩
    have sur : Function.Surjective f := by
      intro x
      obtain ⟨p,h⟩ := FiniteClosure.exists_code.1 x.2
      exact ⟨p,Subtype.ext h⟩
    rw [Nat.cast_succ,← Order.succ_eq_add_one,aux_succ]
    letI := Finite.of_surjective f sur
    exact Set.toFinite (FiniteClosure.step a).toSet

namespace CanonicalOrder

theorem finite_predecessors {x p : ZFSet.{u}} (hx : x ∈ level 1) (hp : HasPredecessors x p) : p.toSet.Finite := by
  rw [← aux_omega_mul, mul_one,mem_aux_limit Ordinal.isLimit_omega0] at hx
  obtain ⟨ξ,hξ,hx⟩ := hx
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 hξ
  apply (finite_aux_nat n).subset
  intro z hz
  have h := (before_iff hx).1 ((hp z).1 hz)
  obtain ⟨a,ha,b,_,e⟩ := ZFSet.mem_prod.1 (Auxiliary.order_subset_prod _ h)
  exact (ZFSet.pair_inj.1 e).1.symm ▸ ha

theorem predecessors_ssubset {α : Ordinal.{u}} {x y p q : ZFSet.{u}} (hx : x ∈ level α) (hy : y ∈ level α)
    (hp : HasPredecessors x p) (hq : HasPredecessors y q) (lt : before x y) : p.toSet ⊂ q.toSet := by
  let R := fun a b : (level α).toSet => before a.1 b.1
  letI : IsWellOrder _ R := wellOrder α
  let a : (level α).toSet := ⟨x,hx⟩
  let b : (level α).toSet := ⟨y,hy⟩
  apply lt_of_le_of_ne
  · intro z hz
    have zx := (hp z).1 hz
    have stage := (before_iff (show x ∈ aux (ω*α) from by simpa only [aux_omega_mul] using hx)).1 zx
    obtain ⟨s,hs,t,_,e⟩ := ZFSet.mem_prod.1 (Auxiliary.order_subset_prod _ stage)
    have zmem : z ∈ level α := (ZFSet.pair_inj.1 e).1.symm ▸ (aux_omega_mul α ▸ hs)
    let c : (level α).toSet := ⟨z,zmem⟩
    exact (hq z).2 (trans_of R (a := c) (b := a) (c := b) zx lt)
  · intro e
    have h : x ∈ p.toSet := e.symm ▸ (show x ∈ q.toSet from (hq x).2 lt)
    exact irrefl_of R a ((hp x).1 h)

end CanonicalOrder
end
end Square.Jensen
