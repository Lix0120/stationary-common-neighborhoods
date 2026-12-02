import StationaryPH.Square.Projectum

namespace Square.Jensen
open private strong_of_greatest from StationaryPH.Square.Projectum
open Set Function
universe u
noncomputable section

/-- Σₙ formulas in the membership language with one unary predicate. Each
unbounded quantifier block is finite. -/
inductive SigmaFormula : ℕ → Type → Type 1
  | bounded {ι} (φ : PredicateDelta ι) : SigmaFormula 0 ι
  | existsNot {n ι} (σ : Type) [Fintype σ] (φ : SigmaFormula n (ι ⊕ σ)) : SigmaFormula (n+1) ι

namespace SigmaFormula
variable {ι τ : Type} {n : ℕ}

def eval (W A : Set ZFSet.{u}) : {n : ℕ} → {ι : Type} → SigmaFormula n ι → (ι → W) → Prop
  | _,_,.bounded φ,v => φ.eval A (fun i => (v i).1)
  | _,_,@SigmaFormula.existsNot _ _ σ _ φ,v => ∃ w : σ → W, ¬ φ.eval W A (Sum.elim v w)

def map : {n : ℕ} → {ι τ : Type} → (ι → τ) → SigmaFormula n ι → SigmaFormula n τ
  | _,_,_,f,.bounded φ => .bounded (φ.map f)
  | _,_,_,f,@SigmaFormula.existsNot _ _ σ _ φ => .existsNot σ (φ.map (Sum.map f id))

theorem eval_map (φ : SigmaFormula n ι) (W A : Set ZFSet.{u}) (f : ι → τ) (v : τ → W) :
    (φ.map f).eval W A v ↔ φ.eval W A (v ∘ f) := by
  induction φ generalizing τ with
  | bounded φ => exact φ.eval_map _ _ _
  | existsNot σ φ ih =>
    apply exists_congr; intro w; apply not_congr
    have eq : Sum.elim v w ∘ Sum.map f id = Sum.elim (v ∘ f) w := by funext i; cases i <;> rfl
    exact (ih _ _).trans (iff_of_eq (congrArg (φ.eval W A) eq))

private def op (b : Bool) (P Q : Prop) := if b then P ∨ Q else P ∧ Q

private def join : {n : ℕ} → {ι : Type} → (b : Bool) → SigmaFormula n ι → SigmaFormula n ι → SigmaFormula n ι
  | _,_,false,.bounded φ,.bounded ψ => .bounded (φ.conj ψ)
  | _,_,true,.bounded φ,.bounded ψ => .bounded (φ.neg.conj ψ.neg).neg
  | _+1,_,b,@SigmaFormula.existsNot _ _ σ _ φ,@SigmaFormula.existsNot _ _ τ _ ψ =>
    .existsNot (σ ⊕ τ) (join (!b) (φ.map (Sum.map id Sum.inl)) (ψ.map (Sum.map id Sum.inr)))

private theorem eval_join (b : Bool) (φ ψ : SigmaFormula n ι) (W A : Set ZFSet.{u}) (ne : W.Nonempty) (v : ι → W) :
    (join b φ ψ).eval W A v ↔ op b (φ.eval W A v) (ψ.eval W A v) := by
  obtain ⟨d,hd⟩ := ne
  let d' : W := ⟨d,hd⟩
  induction n generalizing ι b with
  | zero =>
    cases φ with | bounded φ =>
      cases ψ with | bounded ψ =>
        cases b <;> simp [join,eval,PredicateDelta.eval,op,← not_or]
  | succ k ih =>
    cases φ with | existsNot σ φ =>
      cases ψ with | existsNot τ ψ =>
        let F := φ.map (Sum.map id (Sum.inl : σ → σ ⊕ τ))
        let G := ψ.map (Sum.map id (Sum.inr : τ → σ ⊕ τ))
        have eq (t : σ ⊕ τ → W) : (join (!b) F G).eval W A (Sum.elim v t) ↔
            op (!b) (φ.eval W A (Sum.elim v (t ∘ Sum.inl))) (ψ.eval W A (Sum.elim v (t ∘ Sum.inr))) := by
          have ef : Sum.elim v t ∘ Sum.map id (Sum.inl : σ → σ ⊕ τ) = Sum.elim v (t ∘ Sum.inl) := by funext i; cases i <;> rfl
          have eg : Sum.elim v t ∘ Sum.map id (Sum.inr : τ → σ ⊕ τ) = Sum.elim v (t ∘ Sum.inr) := by funext i; cases i <;> rfl
          refine (ih (!b) F G (Sum.elim v t)).trans ?_
          simp only [F,G,eval_map,ef,eg]
        change (∃ t : σ ⊕ τ → W, ¬ (join (!b) F G).eval W A (Sum.elim v t)) ↔ _
        simp only [eq]
        cases b
        · simp only [Bool.not_false,op,if_true,if_false,Bool.false_eq_true,not_or,eval]
          exact ⟨fun ⟨t,h,j⟩ => ⟨⟨t ∘ Sum.inl,h⟩,⟨t ∘ Sum.inr,j⟩⟩,fun ⟨⟨s,h⟩,⟨t,j⟩⟩ => ⟨Sum.elim s t,h,j⟩⟩
        · simp only [Bool.not_true,op,if_true,if_false,Bool.false_eq_true,not_and_or,eval]
          constructor
          · rintro ⟨t,h|h⟩
            · exact Or.inl ⟨_,h⟩
            · exact Or.inr ⟨_,h⟩
          · rintro (⟨s,h⟩|⟨t,h⟩)
            · exact ⟨Sum.elim s (fun _ => d'),Or.inl h⟩
            · exact ⟨Sum.elim (fun _ => d') t,Or.inr h⟩

def conj (φ ψ : SigmaFormula n ι) := join false φ ψ
def disj (φ ψ : SigmaFormula n ι) := join true φ ψ

theorem eval_conj (φ ψ : SigmaFormula n ι) (W A : Set ZFSet.{u}) (ne : W.Nonempty) (v : ι → W) :
    (φ.conj ψ).eval W A v ↔ φ.eval W A v ∧ ψ.eval W A v := eval_join false φ ψ W A ne v

theorem eval_disj (φ ψ : SigmaFormula n ι) (W A : Set ZFSet.{u}) (ne : W.Nonempty) (v : ι → W) :
    (φ.disj ψ).eval W A v ↔ φ.eval W A v ∨ ψ.eval W A v := eval_join true φ ψ W A ne v

/-- Joining two existential blocks preserves the complexity of a Σₙ formula, n ≥ 1. -/
def exBlock {σ : Type} [Fintype σ] (φ : SigmaFormula (n+1) (ι ⊕ σ)) : SigmaFormula (n+1) ι := by
  cases φ with | existsNot τ ψ =>
    exact .existsNot (σ ⊕ τ) (ψ.map (Sum.elim (Sum.map id Sum.inl) (fun j => Sum.inr (Sum.inr j))))

theorem eval_exBlock {σ : Type} [Fintype σ] (φ : SigmaFormula (n+1) (ι ⊕ σ)) (W A : Set ZFSet.{u}) (v : ι → W) :
    φ.exBlock.eval W A v ↔ ∃ w : σ → W, φ.eval W A (Sum.elim v w) := by
  cases φ with | existsNot τ ψ =>
    let f : (ι ⊕ σ) ⊕ τ → ι ⊕ (σ ⊕ τ) := Sum.elim (Sum.map id Sum.inl) (fun j => Sum.inr (Sum.inr j))
    change (∃ t : σ ⊕ τ → W, ¬ (ψ.map f).eval W A (Sum.elim v t)) ↔ _
    have eq (t : σ ⊕ τ → W) : Sum.elim v t ∘ f = Sum.elim (Sum.elim v (t ∘ Sum.inl)) (t ∘ Sum.inr) := by
      funext i; rcases i with (i|i)|i <;> rfl
    simp only [eval_map,eq,eval]
    exact ⟨fun ⟨t,h⟩ => ⟨t ∘ Sum.inl,t ∘ Sum.inr,h⟩,fun ⟨s,t,h⟩ => ⟨Sum.elim s t,h⟩⟩

def negNext (φ : SigmaFormula n ι) : SigmaFormula (n+1) ι :=
  .existsNot Empty (φ.map (Sum.inl : ι → ι ⊕ Empty))

theorem eval_negNext (φ : SigmaFormula n ι) (W A : Set ZFSet.{u}) (v : ι → W) :
    φ.negNext.eval W A v ↔ ¬ φ.eval W A v := by
  simp only [negNext,eval,eval_map]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨Empty.elim,h⟩⟩

def raise : {n : ℕ} → {ι : Type} → SigmaFormula n ι → SigmaFormula (n+1) ι
  | _,_,.bounded φ => (bounded φ.neg).negNext
  | _,_,@SigmaFormula.existsNot _ _ σ _ φ => .existsNot σ φ.raise

theorem eval_raise (φ : SigmaFormula n ι) (W A : Set ZFSet.{u}) (v : ι → W) :
    φ.raise.eval W A v ↔ φ.eval W A v := by
  induction φ with
  | bounded φ => exact (eval_negNext _ _ _ _).trans not_not
  | existsNot σ φ ih => exact exists_congr fun t => not_congr (ih (Sum.elim v t))

end SigmaFormula

/-- A relation on (Jα,A) defined by a Σₙ formula with parameters. -/
def SigmaNAt (n : ℕ) (α : Ordinal.{u}) (A : Set ZFSet.{u}) {ι : Type} (P : (ι → (level α).toSet) → Prop) :=
  ∃ (σ : Type) (_ : Fintype σ) (p : σ → (level α).toSet) (φ : SigmaFormula n (ι ⊕ σ)),
    ∀ v, φ.eval (level α).toSet A (Sum.elim v p) ↔ P v

def sigmaProjectum (n : ℕ) (α : Ordinal.{u}) :=
  projectum α {A | SigmaNAt n α ∅ (fun v : Unit → (level α).toSet => (v ()).1 ∈ A)}

namespace SigmaNAt
variable {n : ℕ} {α : Ordinal.{u}} {A : Set ZFSet.{u}} {ι : Type} {P : (ι → (level α).toSet) → Prop}

theorem raise (h : SigmaNAt n α A P) : SigmaNAt (n+1) α A P := by
  obtain ⟨σ,s,p,φ,e⟩ := h
  exact ⟨σ,s,p,φ.raise,fun v => (φ.eval_raise _ _ _).trans (e v)⟩

theorem negNext (h : SigmaNAt n α A P) : SigmaNAt (n+1) α A (fun v => ¬P v) := by
  obtain ⟨σ,s,p,φ,e⟩ := h
  exact ⟨σ,s,p,φ.negNext,fun v => (φ.eval_negNext _ _ _).trans (not_congr (e v))⟩

theorem one_iff (ne : (level α).toSet.Nonempty) : SigmaNAt 1 α ∅ P ↔ SigmaAt α P := by
  constructor
  · rintro ⟨σ,s,p,φ,e⟩
    cases φ with | existsNot τ φ =>
      cases φ with | bounded φ =>
        let k := Fintype.card τ
        let equiv := Fintype.equivFin τ
        let f : (ι ⊕ σ) ⊕ τ → (ι ⊕ σ) ⊕ Fin k := Sum.map id equiv
        let F := (SigmaDef.ofDelta.{u} (φ.neg.map f)).exTuple
        refine ⟨σ,s,p,_,F,fun v => ?_⟩
        apply Iff.trans _ (e v)
        change (∃ t : Fin k → (level α).toSet, (φ.neg.map f).eval ∅ (fun i => (Sum.elim (Sum.elim v p) t i).1)) ↔ _
        simp only [PredicateDelta.eval_map,PredicateDelta.eval,SigmaFormula.eval]
        let vp := Sum.elim v p
        have E (t : Fin k → (level α).toSet) : (fun i => (Sum.elim vp t i).1) ∘ f = fun i => (Sum.elim vp (t ∘ equiv) i).1 := by
          funext i; cases i <;> rfl
        refine ⟨fun ⟨t,h⟩ => ⟨t ∘ equiv,E t ▸ h⟩,?_⟩
        rintro ⟨t,h⟩
        refine ⟨t ∘ equiv.symm,?_⟩
        have eq : (t ∘ equiv.symm) ∘ equiv = t := by funext i; simp
        have T := E (t ∘ equiv.symm)
        rw [eq] at T
        exact T.symm ▸ h
  · rintro ⟨σ,s,p,F,⟨φ,hφ⟩,e⟩
    let f : Option (ι ⊕ σ) → (ι ⊕ σ) ⊕ Unit := fun i => i.elim (Sum.inr ()) Sum.inl
    let ψ := SigmaFormula.existsNot Unit (SigmaFormula.bounded ((φ.map f).neg))
    refine ⟨σ,s,p,ψ,fun v => ?_⟩
    apply Iff.trans _ ((hφ α ∅ ne (Sum.elim v p)).trans (e v))
    let vp := Sum.elim v p
    have E (w : Unit → (level α).toSet) : (fun i => (Sum.elim vp w i).1) ∘ f = env (fun i => (vp i).1) (w ()).1 := by
      funext i; cases i <;> rfl
    simp only [ψ,SigmaFormula.eval,PredicateDelta.eval,PredicateDelta.eval_map,not_not]
    exact ⟨fun ⟨w,h⟩ => ⟨w (),E w ▸ h⟩,fun ⟨t,h⟩ => ⟨fun _ => t,(E (fun _ => t)).symm ▸ h⟩⟩

theorem mono {m : ℕ} (le : n ≤ m) (h : SigmaNAt n α A P) : SigmaNAt m α A P := by
  induction le with | refl => exact h | step _ ih => exact ih.raise

end SigmaNAt

theorem sigmaProjectum_zero (α : Ordinal.{u}) : sigmaProjectum 0 α = α := by
  apply le_antisymm (projectum_greatest _ _).1.1
  apply (projectum_greatest _ _).2
  refine ⟨le_rfl,?_⟩
  rintro A ⟨σ,s,p,φ,e⟩ d hd
  cases φ with | bounded φ =>
    let f : Unit ⊕ σ → Option (Unit ⊕ σ) := Sum.elim (fun _ => none) (fun j => some (Sum.inr j))
    let t := (Term.var (Sum.inl () : Unit ⊕ σ)).separate (φ.erase.map f)
    let w := Sum.elim (fun _ : Unit => d) (fun j : σ => (p j).1)
    let equiv := Fintype.equivFin (Unit ⊕ σ)
    have hw (i : Unit ⊕ σ) : w i ∈ level α := by rcases i with _|j; exacts [hd,(p j).2]
    have closed := Closed.term (level_closed α) (t.substitute (fun i => Term.var (equiv i))) (w ∘ equiv.symm)
      (fun i => hw (equiv.symm i))
    simp only [Term.eval_substitute,Term.eval,comp_apply,Equiv.symm_apply_apply] at closed
    suffices eq : d.sep (· ∈ A) = t.eval w from eq ▸ closed
    apply ZFSet.ext; intro z
    rw [ZFSet.mem_sep,Term.mem_separate,Delta.eval_map,PredicateDelta.eval_erase]
    apply and_congr_right; intro hz
    let x : (level α).toSet := ⟨z,level_transitive _ _ hd hz⟩
    have eq : env w z ∘ f = fun i => (Sum.elim (fun _ : Unit => x) p i).1 := by funext i; cases i <;> rfl
    exact (e (fun _ => x)).symm.trans (iff_of_eq (congrArg (φ.eval ∅) eq.symm))

theorem sigmaProjectum_antitone (α : Ordinal.{u}) (n : ℕ) : sigmaProjectum (n+1) α ≤ sigmaProjectum n α := by
  have h := (projectum_greatest α {A | SigmaNAt (n+1) α ∅ (fun v : Unit → (level α).toSet => (v ()).1 ∈ A)}).1
  exact (projectum_greatest _ _).2 ⟨h.1,fun A hA => h.2 A (SigmaNAt.raise hA)⟩

theorem sigmaProjectum_one (α : Ordinal.{u}) : sigmaProjectum 1 α = firstProjectum α := by
  rcases eq_or_lt_of_le (Ordinal.zero_le α) with e|pos
  · subst α
    exact le_antisymm ((projectum_greatest _ _).1.1.trans (Ordinal.zero_le _))
      ((projectum_greatest _ _).1.1.trans (Ordinal.zero_le _))
  have ne : (level α).toSet.Nonempty := ⟨level 0,level_mem_level pos⟩
  exact congrArg (projectum α) (Set.ext (fun _ => SigmaNAt.one_iff ne))

theorem sigmaProjectum_stronglyAdmissible {α : Ordinal.{u}} (pos : 0 < α) (n : ℕ) :
    StronglyAdmissible (sigmaProjectum (n+1) α) := by
  let C : Set (Set ZFSet.{u}) := {A | SigmaNAt (n+1) α ∅ (fun v : Unit → (level α).toSet => (v ()).1 ∈ A)}
  let ρ := projectum α C
  have h := (projectum_greatest α C).1
  have hρ : 0 < ρ := Order.one_le_iff_pos.1 (one_le_projectum pos C)
  have ne : (level α).toSet.Nonempty := ⟨level 0,level_mem_level pos⟩
  apply (strongAdmissible_iff hρ).1.2
  have H : ∀ A, SigmaPredicate α A → Amenable (level ρ).toSet A :=
    fun A ha => h.2 A ((SigmaNAt.one_iff ne).2 ha |>.mono (Nat.succ_le_succ (Nat.zero_le n)))
  exact strong_of_greatest h.1 H

end
end Square.Jensen
