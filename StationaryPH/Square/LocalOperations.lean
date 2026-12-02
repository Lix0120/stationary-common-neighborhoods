import StationaryPH.Square.PairEnumeration

namespace Square.Jensen
open Set Function Extraction.InternalSets
universe u
noncomputable section

theorem SigmaDef.disj {ι : Type} {P Q : SigmaDef.Pred.{u} ι} (h : SigmaDef P) (k : SigmaDef Q) :
    SigmaDef (fun α A v => P α A v ∨ Q α A v) := by
  obtain ⟨φ,hφ⟩ := h
  obtain ⟨ψ,hψ⟩ := k
  refine ⟨(φ.neg.conj ψ.neg).neg,fun α A ne v => ?_⟩
  change (∃ t : (level α).toSet, ¬(¬φ.eval A (env (fun i => (v i).1) t.1) ∧ ¬ψ.eval A (env (fun i => (v i).1) t.1))) ↔ P α A v ∨ Q α A v
  simp only [← not_or,not_not,exists_or,hφ α A ne v,hψ α A ne v]

namespace SigmaAt
variable {α : Ordinal.{u}} {ι : Type}

theorem disj {P Q : (ι → (level α).toSet) → Prop} (h : SigmaAt α P) (k : SigmaAt α Q) :
    SigmaAt α (fun v => P v ∨ Q v) := by
  obtain ⟨σ,t,p,R,d,e⟩ := h
  obtain ⟨υ,s,q,U,b,a⟩ := k
  let f : ι ⊕ σ → ι ⊕ (σ ⊕ υ) := Sum.map id Sum.inl
  let g : ι ⊕ υ → ι ⊕ (σ ⊕ υ) := Sum.map id Sum.inr
  refine ⟨σ ⊕ υ,inferInstance,Sum.elim p q,_,(d.map f).disj (b.map g),fun v => ?_⟩
  let w := Sum.elim v (Sum.elim p q)
  have ef : w ∘ f = Sum.elim v p := by funext i; cases i <;> rfl
  have eg : w ∘ g = Sum.elim v q := by funext i; cases i <;> rfl
  change R α ∅ (w ∘ f) ∨ U α ∅ (w ∘ g) ↔ _
  rw [ef,eg,e,a]

theorem param {σ : Type} [Fintype σ] (p : σ → (level α).toSet) {R : SigmaDef.Pred.{u} (ι ⊕ σ)} (h : SigmaDef R) :
    SigmaAt α (fun v => R α ∅ (Sum.elim v p)) := ⟨σ,inferInstance,p,_,h,fun _ => Iff.rfl⟩

theorem eqConst (i : ι) (z : (level α).toSet) : SigmaAt α (fun v => v i = z) :=
  param (fun _ : Unit => z) (SigmaDef.eq (Sum.inl i) (Sum.inr ()))

theorem notMemConst (i : ι) (z : (level α).toSet) : SigmaAt α (fun v => (v i).1 ∉ z.1) :=
  param (fun _ : Unit => z) (SigmaDef.ofDelta (.pure (.neg (.mem (Sum.inl i) (Sum.inr ())))))

theorem appConst [Fintype ι] (i y : ι) (g : (level α).toSet) :
    SigmaAt α (fun v => (v y).1 = valueAt g.1 (v i).1) := by
  let x : Term (ι ⊕ Unit) := .var (Sum.inl i)
  let f : Term (ι ⊕ Unit) := .var (Sum.inr ())
  let h := simple_eq (simple_var (Sum.inl y : ι ⊕ Unit)) (f.app x).simple
  apply (param (fun _ : Unit => g) (SigmaDef.ofDelta (.pure h.choose))).congr
  intro v
  apply (h.choose_spec _).trans
  dsimp only; rw [Term.eval_app]; rfl

end SigmaAt
end
end Square.Jensen
