import StationaryPH.Square.LimitPairs
import StationaryPH.Forcing.SeedComplete

namespace Square.Jensen.OrdinalPairs
open Set Function Extraction.InternalSets
open Constructible (ordinal ordinal_rank_eq rank_ordinal mem_ordinal)
open private FiniteClosure.dom FiniteClosure.eval_dom from StationaryPH.Square.OrderFormula
open private succ_ordinal from StationaryPH.Square.JensenHeight
open private Skolem.finiteOrdinal from StationaryPH.Square.BoundedEvaluation
open private Forcing.mem_natCode from StationaryPH.Forcing.SeedComplete
open scoped Ordinal
universe u
noncomputable section

private def adds (h a n x : ZFSet.{u}) := valueAt h ∅ = a ∧ valueAt h n = x ∧
  ∀ k ∈ n, valueAt h (Insert.insert k k) = Insert.insert (valueAt h k) (valueAt h k)

private theorem bAdds : Bounded (fun v : Fin 4 → ZFSet.{u} => adds (v 0) (v 1) (v 2) (v 3)) := by
  let h := Term.var (0 : Fin 4)
  let k : Term (Option (Fin 4)) := Term.bound
  let step := simple_eq (h.lift.app (FiniteClosure.dom k)).simple (FiniteClosure.dom (h.lift.app k)).simple
  apply ((simple_eq (h.app h.empty).simple (simple_var (1 : Fin 4))).conj
    ((simple_eq (h.app (.var 2)).simple (simple_var (3 : Fin 4))).conj (.all 2 step))).congr
  intro v
  simp only [adds,Term.eval_app,FiniteClosure.eval_dom,Term.eval_empty,h,k,Term.eval_lift,Term.eval]; rfl

private theorem sound {h a x : ZFSet.{u}} {n : ℕ} {ν : Ordinal.{u}} (ha : a = ordinal ν)
    (hs : adds h a (natCode n) x) : x = ordinal (ν+n) := by
  have H (k : ℕ) (hk : k ≤ n) : valueAt h (natCode k) = ordinal (ν+k) := by
    induction k with
    | zero => simpa only [Nat.cast_zero,add_zero] using hs.1.trans ha
    | succ k ih =>
      have hlt : k < n := hk
      have hm : natCode k ∈ natCode n := (Forcing.mem_natCode _ _).2 ⟨k,hlt,rfl⟩
      have eq := hs.2.2 (natCode k) hm
      rw [Coding.natCode_succ,eq,ih (Nat.le_of_lt hlt),Nat.cast_succ,← add_assoc,← Order.succ_eq_add_one,succ_ordinal]
  exact hs.2.1.symm.trans (H _ le_rfl)

private theorem complete {α ν : Ordinal.{u}} {n : ℕ} (hn : ν+n < ω*α) :
    ∃ h : (level α).toSet, adds h.1 (ordinal ν) (natCode n) (ordinal (ν+n)) := by
  let p (i : Fin (n+1)) := natCode.{u} i.val
  let v (i : Fin (n+1)) := ordinal.{u} (ν+i.val)
  let G := graph p v
  have vals (i : Fin (n+1)) : valueAt G (p i) = v i := valueAt_graph (f := v) (show Injective p from Coding.natCode_injective.comp Fin.val_injective) i
  have hG : G ∈ level α := by
    apply Satisfaction.range_fin_mem (level_closed _) ⟨ordinal (ν+n),(ordinal_mem_level _ _).2 hn⟩
    intro i
    exact Closed.pairCode (level_closed _) (Expression.natCode_mem_closed (level_closed _) ⟨ordinal (ν+n),(ordinal_mem_level _ _).2 hn⟩ _)
      ((ordinal_mem_level _ _).2 ((add_le_add_left (Nat.cast_le.2 (Nat.le_of_lt_succ i.isLt)) ν).trans_lt hn))
  refine ⟨⟨G,hG⟩,?_,vals (Fin.last n),?_⟩
  · simpa only [p,v,Fin.val_zero,Nat.cast_zero,add_zero] using vals 0
  · intro z hz
    obtain ⟨k,hk,rfl⟩ := (Forcing.mem_natCode _ _).1 hz
    let i : Fin (n+1) := ⟨k,by omega⟩
    let j : Fin (n+1) := ⟨k+1,by omega⟩
    have ei : valueAt G (natCode k) = ordinal (ν+k) := vals i
    have ej : valueAt G (natCode (k+1)) = ordinal (ν+(k+1 : ℕ)) := vals j
    rw [← Coding.natCode_succ,ei,ej,Nat.cast_succ,← add_assoc,← Order.succ_eq_add_one,succ_ordinal]

/-- Addition of a finite ordinal to ν at a successor level of height ν+ω. -/
theorem finite_addition {α ν : Ordinal.{u}} (hθ : ω*α = ν+ω) (hω : ω < ω*α) :
    SigmaAt α (fun v : Fin 2 → (level α).toSet => ∃ k : ℕ,
      (v 0).1 = ordinal (ν+k) ∧ (v 1).1 = ordinal (k : Ordinal.{u})) := by
  let I := (Fin 2 ⊕ Fin 2)
  let f : Fin 4 → Option I := ![none,some (Sum.inr 0),some (Sum.inl 1),some (Sum.inl 0)]
  let R := (SigmaDef.ofDelta.{u} (.pure (bAdds.choose.map f))).ex
  let finite := SigmaDef.ofDelta.{u} (PredicateDelta.pure (Delta.mem (Sum.inl (1 : Fin 2)) (Sum.inr (1 : Fin 2))))
  have hν : ν < ω*α := by rw [hθ]; simpa only [add_zero] using add_lt_add_left Ordinal.omega0_pos ν
  let p : Fin 2 → (level α).toSet := ![⟨ordinal ν,(ordinal_mem_level _ _).2 hν⟩,⟨ordinal ω,(ordinal_mem_level _ _).2 hω⟩]
  apply (SigmaAt.param p (finite.conj R)).congr
  intro w
  have E (d : (level α).toSet) : (bAdds.choose.map f).eval (fun i : Option I => (i.elim d (Sum.elim w p)).1) ↔
      adds d.1 (ordinal ν) (w 1).1 (w 0).1 := (Delta.eval_map _ _ _).trans (bAdds.choose_spec _)
  constructor
  · rintro ⟨hm,d,hd⟩
    obtain ⟨i,hi,ei⟩ := mem_ordinal.1 (show (w 1).1 ∈ ordinal ω from hm)
    obtain ⟨k,rfl⟩ := Ordinal.lt_omega0.1 hi
    have hk : (w 1).1 = natCode k := ei.symm.trans (Skolem.finiteOrdinal k)
    have hv := (E d).1 hd
    rw [hk] at hv
    exact ⟨k,sound rfl hv,ei.symm⟩
  · rintro ⟨k,e0,e1⟩
    have hn : ν+k < ω*α := hθ ▸ add_lt_add_left (Ordinal.nat_lt_omega0 k) ν
    obtain ⟨d,hd⟩ := complete hn
    refine ⟨?_,d,(E d).2 ?_⟩
    · change (w 1).1 ∈ ordinal ω; rw [e1]; exact mem_ordinal.2 ⟨_,Ordinal.nat_lt_omega0 k,rfl⟩
    · rw [e0,e1,Skolem.finiteOrdinal]; exact hd

end
end Square.Jensen.OrdinalPairs
