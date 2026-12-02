import StationaryPH.Square.OrdinalEnumeration

namespace Square.Jensen
open Set Function FirstOrder Forcing Forcing.SetFormula
open Projection (add)
universe u
noncomputable section

/-- Σ₁ definability over Jα with a finite tuple of parameters. -/
def SigmaAt (α : Ordinal.{u}) {ι : Type} (P : (ι → (level α).toSet) → Prop) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (p : σ → (level α).toSet) (R : SigmaDef.Pred.{u} (ι ⊕ σ)),
    SigmaDef R ∧ ∀ v, R α ∅ (Sum.elim v p) ↔ P v

namespace SigmaAt
variable {α : Ordinal.{u}} {ι τ : Type} {P Q : (ι → (level α).toSet) → Prop}

theorem uniform (R : SigmaDef.Pred.{u} ι) (h : SigmaDef R) : SigmaAt α (R α ∅) :=
  ⟨Empty,inferInstance,Empty.elim,_,h.map (Sum.inl : ι → ι ⊕ Empty),fun _ => Iff.rfl⟩

theorem congr (h : SigmaAt α P) (eq : ∀ v, P v ↔ Q v) : SigmaAt α Q := by
  obtain ⟨σ,t,p,R,d,e⟩ := h
  exact ⟨σ,t,p,R,d,fun v => (e _).trans (eq v)⟩

theorem map (h : SigmaAt α P) (f : ι → τ) : SigmaAt α (fun v => P (v ∘ f)) := by
  obtain ⟨σ,t,p,R,d,e⟩ := h
  refine ⟨σ,t,p,_,d.map (Sum.map f id),fun v => ?_⟩
  have eq : Sum.elim v p ∘ Sum.map f id = Sum.elim (v ∘ f) p := by funext i; cases i <;> rfl
  exact eq ▸ e _

theorem conj (h : SigmaAt α P) (k : SigmaAt α Q) : SigmaAt α (fun v => P v ∧ Q v) := by
  obtain ⟨σ,t,p,R,d,e⟩ := h
  obtain ⟨υ,s,q,U,b,a⟩ := k
  let f : ι ⊕ σ → ι ⊕ (σ ⊕ υ) := Sum.map id Sum.inl
  let g : ι ⊕ υ → ι ⊕ (σ ⊕ υ) := Sum.map id Sum.inr
  refine ⟨σ ⊕ υ,inferInstance,Sum.elim p q,_,(d.map f).conj (b.map g),fun v => ?_⟩
  let w := Sum.elim v (Sum.elim p q)
  have ef : w ∘ f = Sum.elim v p := by funext i; cases i <;> rfl
  have eg : w ∘ g = Sum.elim v q := by funext i; cases i <;> rfl
  change R α ∅ (w ∘ f) ∧ U α ∅ (w ∘ g) ↔ _
  rw [ef,eg,e,a]

theorem ex {R : (Option ι → (level α).toSet) → Prop} (h : SigmaAt α R) :
    SigmaAt α (fun v => ∃ x : (level α).toSet, R (add v x)) := by
  obtain ⟨σ,t,p,F,d,e⟩ := h
  let f : Option ι ⊕ σ → Option (ι ⊕ σ) := Sum.elim (Option.map Sum.inl) (fun j => some (Sum.inr j))
  refine ⟨σ,t,p,_,(d.map f).ex,fun v => exists_congr fun x => ?_⟩
  have eq : add (Sum.elim v p) x ∘ f = Sum.elim (add v x) p := by
    funext i; rcases i with (_|j)|j <;> rfl
  exact eq ▸ e _

theorem fix {R : (ι ⊕ τ → (level α).toSet) → Prop} [Fintype τ] (h : SigmaAt α R) (q : τ → (level α).toSet) :
    SigmaAt α (fun v => R (Sum.elim v q)) := by
  obtain ⟨σ,t,p,F,d,e⟩ := h
  let f : (ι ⊕ τ) ⊕ σ → ι ⊕ (τ ⊕ σ) := Sum.elim (Sum.map id Sum.inl) (fun j => Sum.inr (Sum.inr j))
  refine ⟨τ ⊕ σ,inferInstance,Sum.elim q p,_,d.map f,fun v => ?_⟩
  have eq : Sum.elim v (Sum.elim q p) ∘ f = Sum.elim (Sum.elim v q) p := by funext j; rcases j with (j|j)|j <;> rfl
  exact eq ▸ e _

theorem exTuple {n : ℕ} {R : (ι ⊕ Fin n → (level α).toSet) → Prop} (h : SigmaAt α R) :
    SigmaAt α (fun v => ∃ x : Fin n → (level α).toSet, R (Sum.elim v x)) := by
  obtain ⟨σ,t,p,F,d,e⟩ := h
  let f : (ι ⊕ Fin n) ⊕ σ → (ι ⊕ σ) ⊕ Fin n := Sum.elim (Sum.elim (fun j => Sum.inl (Sum.inl j)) Sum.inr) (fun j => Sum.inl (Sum.inr j))
  refine ⟨σ,t,p,_,(d.map f).exTuple,fun v => exists_congr fun x => ?_⟩
  have eq : Sum.elim (Sum.elim v p) x ∘ f = Sum.elim (Sum.elim v x) p := by funext j; rcases j with (j|j)|j <;> rfl
  exact eq ▸ e _

/-- The subset of a J-level given by a Σ₁ formula is in its successor level. -/
theorem mem_succ {s : ZFSet.{u}} (sub : s ⊆ level α) {R : (Unit → (level α).toSet) → Prop}
    (hr : SigmaAt α R) (mem : ∀ x : (level α).toSet, x.1 ∈ s ↔ R (fun _ => x)) : s ∈ level (Order.succ α) := by
  obtain ⟨σ,t,p,F,⟨φ,hφ⟩,e⟩ := hr
  let f : Fml (Unit ⊕ σ) := exSets fun l z => φ.erase.toFml (fun i => some (i.elim z l))
  rw [level_succ]
  apply Def_subset_rud
  apply Constructible.definable_subset sub f p
  intro x
  let v : Unit ⊕ σ → (level α).toSet := Sum.elim (fun _ => x) p
  apply (mem x).trans ((e _).symm.trans ((hφ α ∅ ⟨x.1,x.2⟩ v).symm.trans ?_))
  rw [realize_exSets]
  apply exists_congr; intro w
  apply (φ.eval_erase _).symm.trans
  let l : Option (Unit ⊕ σ) → Option ((Unit ⊕ σ) ⊕ Unit) := fun i => some (i.elim (Sum.inr ()) Sum.inl)
  have E := φ.erase.realize_toFml (level_transitive α) l (extend v w)
  refine Iff.trans ?_ E.symm
  have ev : env (fun i => (v i).1) w.1 = fun i => (l i).elim (level α) (fun j => ((extend v w) j).1) := by
    funext i; cases i <;> rfl
  rw [ev]

end SigmaAt
end
end Square.Jensen
