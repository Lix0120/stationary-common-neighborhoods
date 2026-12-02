import StationaryPH.Square.JensenCodes
import StationaryPH.Square.JensenDefinition

namespace Square.Jensen
open Set FirstOrder Forcing Forcing.SetFormula
universe u v
noncomputable section

namespace Expression
variable {σ : Type v}

/-- A finite list of parameters for a term. -/
theorem finite_parameters (t : Expression σ) :
    ∃ (n : ℕ) (p : Fin n → σ) (s : Expression (Fin n)), s.bind (fun i => .leaf (p i)) = t := by
  induction t with
  | leaf a => exact ⟨1,fun _ => a,.leaf 0,rfl⟩
  | node k a b c ha hb hc =>
    obtain ⟨l,p,a',ha⟩ := ha
    obtain ⟨m,q,b',hb⟩ := hb
    obtain ⟨n,r,c',hc⟩ := hc
    let T := Fin l ⊕ (Fin m ⊕ Fin n)
    let E := Fintype.equivFin T
    let v := Sum.elim p (Sum.elim q r) ∘ E.symm
    let f (i : Fin l) : Expression (Fin (Fintype.card T)) := .leaf (E (Sum.inl i))
    let g (i : Fin m) : Expression (Fin (Fintype.card T)) := .leaf (E (Sum.inr (Sum.inl i)))
    let h (i : Fin n) : Expression (Fin (Fintype.card T)) := .leaf (E (Sum.inr (Sum.inr i)))
    have bv {τ : Type} {g : τ → Expression (Fin (Fintype.card T))} {a : τ → σ} (s : Expression τ)
        (e : ∀ i, (g i).bind (fun k => .leaf (v k)) = .leaf (a i)) :
        (s.bind g).bind (fun k => .leaf (v k)) = s.bind (fun i => .leaf (a i)) := by
      induction s with
      | leaf i => exact e i
      | node k _ _ _ ha hb hc => simp only [bind,ha,hb,hc]
    refine ⟨_,v,.node k (a'.bind f) (b'.bind g) (c'.bind h),?_⟩
    change node k _ _ _ = node k a b c
    rw [bv a' (g := f) (a := p) (fun i => by simp [f,v,bind]),ha,
      bv b' (g := g) (a := q) (fun i => by simp [g,v,bind]),hb,
      bv c' (g := h) (a := r) (fun i => by simp [h,v,bind]),hc]

theorem finite_level_presentation (β : Ordinal.{u}) (x : (level β).toSet) :
    ∃ (n : ℕ) (p : Fin n → Iio β) (s : Expression (Fin n)), s.eval (fun i => level (p i).1) = x.1 := by
  obtain ⟨t,ht⟩ := (mem_level_iff β x.1).1 x.2
  obtain ⟨n,p,s,hs⟩ := t.finite_parameters
  exact ⟨n,p,s,(eval_bind (fun i => leaf (p i)) (fun j : Iio β => level j.1) s).symm.trans ((congrArg (eval (v := fun j : Iio β => level j.1)) hs).trans ht)⟩

theorem simple {ι : Type} (t : Expression ι) : Simple (fun v : ι → ZFSet.{u} => t.eval v) := by
  induction t with
  | leaf i => exact simple_var i
  | node k s t r hs ht hr =>
    let f (i : Fin 3) (v : ι → ZFSet.{u}) := ![s.eval v,t.eval v,r.eval v] i
    have hf (i) : Simple (f i) := by fin_cases i <;> assumption
    have h := (k.term.code id).simple.comp f hf
    have eq (v) : (k.term.code id).eval (fun i => f i v) = (node k s t r).eval v := Term.eval_code _ _ _
    exact funext eq ▸ h

def formula {ι τ : Type} (t : Expression ι) (y : τ) (p : ι → τ) : Fml τ :=
  (simple_eq (simple_var.{u} y) (t.simple.map p)).choose.formula id

theorem realize_formula {W : Set ZFSet.{u}} (hw : Transitive W) {ι τ : Type}
    (t : Expression ι) (y : τ) (p : ι → τ) (ρ : τ → W) :
    (Expression.formula.{u} t y p).Realize ρ ↔ (ρ y).1 = t.eval (fun i => (ρ (p i)).1) :=
  (Delta.absolute hw _ _ _).trans ((simple_eq (simple_var y) (t.simple.map p)).choose_spec _)

end Expression
end
end Square.Jensen
