import StationaryPH.Square.SigmaFormulas

namespace Square.Jensen.SigmaDef
open Set Function Extraction.InternalSets
universe u
noncomputable section
variable {ι : Type}

theorem exTuple {n : ℕ} {P : Pred.{u} (ι ⊕ Fin n)} (h : SigmaDef P) :
    SigmaDef (fun α A v => ∃ z : Fin n → (level α).toSet, P α A (Sum.elim v z)) := by
  induction n generalizing ι with
  | zero =>
    apply (h.map (Sum.elim id Fin.elim0)).congr
    intro α A v
    have e (z : Fin 0 → (level α).toSet) : v ∘ Sum.elim id Fin.elim0 = Sum.elim v z := by
      funext j; cases j with
      | inl => rfl
      | inr i => exact i.elim0
    exact ⟨fun a => ⟨Fin.elim0,e _ ▸ a⟩,fun ⟨z,a⟩ => e z ▸ a⟩
  | succ n ih =>
    let r : ι ⊕ Fin (n+1) → Option ι ⊕ Fin n := Sum.elim (fun i => Sum.inl (some i)) (Fin.cons (Sum.inl none) Sum.inr)
    apply ((ih (h.map r)).ex).congr
    intro α A v
    have e (x : (level α).toSet) (z : Fin n → (level α).toSet) :
        Sum.elim (fun i : Option ι => i.elim x v) z ∘ r = Sum.elim v (Fin.cons x z) := by
      funext j; cases j with
      | inl => rfl
      | inr i => exact Fin.cases rfl (fun _ => rfl) i
    constructor
    · rintro ⟨x,z,hp⟩
      exact ⟨Fin.cons x z,e x z ▸ hp⟩
    · rintro ⟨z,hp⟩
      refine ⟨z 0,Fin.tail z,?_⟩
      rw [e,Fin.cons_self_tail]
      exact hp

theorem eq (i j : ι) : SigmaDef (fun _ _ v => v i = v j : Pred.{u} ι) := by
  let h := simple_eq (simple_var i) (simple_var j)
  exact (ofDelta (.pure h.choose)).congr fun _ _ v => (h.choose_spec (fun k => (v k).1)).trans Subtype.ext_iff.symm

theorem pair [Fintype ι] (i j k : ι) : SigmaDef (fun _ _ v => (v i).1 = ZFSet.pair (v j).1 (v k).1 : Pred.{u} ι) := by
  let h := simple_eq (simple_var i) ((Term.orderedPair (.var j) (.var k)).simple)
  apply (ofDelta (.pure h.choose)).congr
  intro α A v
  apply (h.choose_spec (fun k => (v k).1)).trans
  dsimp only
  rw [Term.eval_orderedPair]; rfl

theorem numeral [Fintype ι] (i : ι) (n : ℕ) : SigmaDef (fun _ _ v => (v i).1 = natCode n : Pred.{u} ι) := by
  let h := simple_eq (simple_var i) ((Expression.natTerm (.var i) n).simple)
  apply (ofDelta (.pure h.choose)).congr
  intro α A v
  apply (h.choose_spec (fun k => (v k).1)).trans
  dsimp only
  rw [Expression.eval_natTerm]

theorem graphAt (i x y : ι) : SigmaDef (fun α A v => ∃ z : (level α).toSet,
    Skolem.matrix.{u}.eval A (env (env ![(v i).1,(v x).1] (v y).1) z.1)) := by
  let f (k : Option (Option (Fin 2))) := k.elim none (fun j => j.elim (some y) (fun a => some (![i,x] a)))
  refine ⟨Skolem.matrix.{u}.map f,fun α A _ v => exists_congr fun z => ?_⟩
  rw [PredicateDelta.eval_map]
  have e : env (fun j => (v j).1) z.1 ∘ f = env (env ![(v i).1,(v x).1] (v y).1) z.1 := by
    funext j; rcases j with _|(_|a)
    · rfl
    · rfl
    · fin_cases a <;> rfl
  rw [e]

theorem graph [Fintype ι] (n : ℕ) (x y : ι) :
    SigmaDef (fun α A v => Skolem.value A α n (v x) = some (v y)) := by
  apply (((numeral (none : Option ι) n).conj (graphAt none (some x) (some y))).ex).congr
  intro α A v
  constructor
  · rintro ⟨i,ei,d,hd⟩
    change i.1 = natCode n at ei
    change Skolem.matrix.eval A (env (env ![i.1,(v x).1] (v y).1) d.1) at hd
    rw [ei] at hd
    exact Skolem.value_eq_some.2 ⟨d,hd⟩
  · intro h
    obtain ⟨d,hd⟩ := Skolem.value_eq_some.1 h
    exact ⟨⟨natCode n,Expression.natCode_mem_closed (level_closed _) ⟨(v x).1,(v x).2⟩ n⟩,rfl,d,hd⟩

end
end Square.Jensen.SigmaDef
