import StationaryPH.Square.JensenWitness

namespace Square.Jensen
open Set FirstOrder
universe u
noncomputable section

/-- The language of (J_α, ∈, B ∩ α, D). -/
inductive Relation : ℕ → Type
  | mem : Relation 2
  | first : Relation 1
  | second : Relation 1

def predicateLanguage : Language := ⟨fun _ => Empty,Relation⟩
  deriving Language.IsRelational

structure Point (X B D : ZFSet.{u}) where
  val : X.toSet

instance (X B D : ZFSet.{u}) : predicateLanguage.Structure (Point X B D) where
  RelMap
    | .mem => fun p => (p 0).val.1 ∈ (p 1).val.1
    | .first => fun p => (p 0).val.1 ∈ B
    | .second => fun p => (p 0).val.1 ∈ D

namespace Relativize

private def variableOf {α : Type*} : predicateLanguage.Term α → α
  | .var a => a
  | .func f _ => nomatch f

private theorem term {X B D : ZFSet.{u}} {α : Type*} (v : α → Point X B D) (t : predicateLanguage.Term α) :
    t.realize v = v (variableOf t) := by cases t with | var => rfl | func f _ => exact nomatch f

private def equal {α : Type} (x y : α) : Delta α :=
  (simple_eq (simple_var.{u} x) (simple_var y)).choose

private theorem eval_equal {α : Type} (x y : α) (v : α → ZFSet.{u}) :
    (equal.{u} x y).eval v ↔ v x = v y := (simple_eq (simple_var x) (simple_var y)).choose_spec _

private def index {n} {ι : Type} (r : Fin n → ι) (t : predicateLanguage.Term (Empty ⊕ Fin n)) :=
  (variableOf t).elim Empty.elim r

private def compile : ∀ {n : ℕ} {ι : Type}, predicateLanguage.BoundedFormula Empty n →
    (Fin n → ι) → ι → ι → ι → Delta ι
  | _,_,.falsum,_,d,_,_ => .mem d d
  | _,_,.equal t s,r,_,_,_ => equal.{u} (index r t) (index r s)
  | _,_,.rel .mem t,r,_,_,_ => .mem (index r (t 0)) (index r (t 1))
  | _,_,.rel .first t,r,_,p,_ => .mem (index r (t 0)) p
  | _,_,.rel .second t,r,_,_,q => .mem (index r (t 0)) q
  | _,_,.imp φ ψ,r,d,p,q => .neg (.conj (compile φ r d p q) (.neg (compile ψ r d p q)))
  | _,_,.all φ,r,d,p,q => .all d (compile φ (Fin.snoc (some ∘ r) none) (some d) (some p) (some q))

private theorem term_index {n} {ι : Type} {X B D : ZFSet.{u}} (s : Fin n → Point X B D)
    (v : ι → ZFSet.{u}) (r : Fin n → ι) (hs : ∀ i, v (r i) = (s i).val.1)
    (t : predicateLanguage.Term (Empty ⊕ Fin n)) :
    v (index r t) = (t.realize (Sum.elim Empty.elim s)).val.1 := by
  rw [term]
  change v ((variableOf t).elim Empty.elim r) = _
  cases h : variableOf t with
  | inl i => exact i.elim
  | inr i => exact hs i

private theorem eval_compile {n} (φ : predicateLanguage.BoundedFormula Empty n) {ι : Type}
    (r : Fin n → ι) (d p q : ι) (v : ι → ZFSet.{u}) {X B D : ZFSet.{u}}
    (hd : v d = X) (hp : v p = B) (hq : v q = D) (s : Fin n → Point X B D)
    (hs : ∀ i, v (r i) = (s i).val.1) :
    (compile.{u} φ r d p q).eval v ↔ φ.Realize Empty.elim s := by
  induction φ generalizing ι with
  | falsum => exact ⟨ZFSet.mem_irrefl _,False.elim⟩
  | equal t g =>
    rw [compile,eval_equal,term_index s v r hs t,term_index s v r hs g]
    change (_ = _) ↔ t.realize (Sum.elim Empty.elim s) = g.realize (Sum.elim Empty.elim s)
    exact ⟨fun h => by cases e : t.realize (Sum.elim Empty.elim s); cases e' : g.realize (Sum.elim Empty.elim s); simp only [e,e'] at h; congr 1; exact Subtype.ext h,
      fun h => congrArg (fun z : Point X B D => z.val.1) h⟩
  | rel R t =>
    cases R with
    | mem =>
      change v (index r (t 0)) ∈ v (index r (t 1)) ↔ _
      rw [term_index s v r hs _,term_index s v r hs _]; rfl
    | first =>
      change v (index r (t 0)) ∈ v p ↔ _
      rw [term_index s v r hs _,hp]; rfl
    | second =>
      change v (index r (t 0)) ∈ v q ↔ _
      rw [term_index s v r hs _,hq]; rfl
  | imp φ ψ ih jh =>
    simp only [compile,Delta.eval,Language.BoundedFormula.realize_imp,ih r d p q v hd hp hq s hs,
      jh r d p q v hd hp hq s hs]; tauto
  | all φ ih =>
    change (∀ z ∈ v d, (compile.{u} φ (Fin.snoc (some ∘ r) none) (some d) (some p) (some q)).eval (env v z)) ↔ _
    rw [hd,Language.BoundedFormula.realize_all]
    have H (z : Point X B D) := ih (Fin.snoc (some ∘ r) none) (some d) (some p) (some q)
      (env v z.val.1) hd hp hq (Fin.snoc s z) (fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]; rfl
        · simp only [Fin.snoc_castSucc]; exact hs j)
    exact ⟨fun h z => (H z).1 (h z.val.1 z.val.2),fun h z hz => (H ⟨⟨z,hz⟩⟩).2 (h _)⟩

/-- Relativization of a sentence over (X, ∈, B, D) to a bounded formula in X,B,D. -/
def sentence (φ : predicateLanguage.Sentence) : Delta (Fin 3) := compile.{u} φ Fin.elim0 0 1 2

theorem eval_sentence (φ : predicateLanguage.Sentence) (X B D : ZFSet.{u}) :
    (sentence.{u} φ).eval ![X,B,D] ↔ Point X B D ⊨ φ :=
  by
    have h := eval_compile φ Fin.elim0 0 1 2 ![X,B,D] rfl rfl rfl (default : Fin 0 → Point X B D) (fun i => i.elim0)
    simpa only [sentence,Language.Sentence.Realize,Language.Formula.Realize,Unique.eq_default (Empty.elim : Empty → Point X B D)] using h

end Relativize

/-- Π¹₁-reflection over J_μ with constructible predicates on μ
(Shelah–Stanley, Proposition 6.1). -/
def Pi11Reflection (μ : Ordinal.{u}) : Prop :=
  ∀ (φ : predicateLanguage.Sentence) (B : ZFSet.{u}), B ∈ Constructible.universeL →
    B ⊆ Constructible.ordinal μ →
    (∀ D ∈ Constructible.universeL, D ⊆ Constructible.ordinal μ → Point (level μ) B D ⊨ φ) →
    ∃ α < μ, ∀ D ∈ Constructible.universeL, D ⊆ Constructible.ordinal α →
      Point (level α) (B ∩ Constructible.ordinal α) D ⊨ φ

theorem counterexample_of_not_pi11 {μ : Ordinal.{u}} (h : ¬ Pi11Reflection μ) :
    ∃ (φ : predicateLanguage.Sentence) (B : ZFSet.{u}), B ∈ Constructible.universeL ∧ B ⊆ Constructible.ordinal μ ∧
      (∀ D ∈ Constructible.universeL, D ⊆ Constructible.ordinal μ → Point (level μ) B D ⊨ φ) ∧
      ∀ α < μ, ∃ D ∈ Constructible.universeL, D ⊆ Constructible.ordinal α ∧
        ¬ (Point (level α) (B ∩ Constructible.ordinal α) D ⊨ φ) := by
  simpa only [Pi11Reflection,not_forall,Classical.not_imp,not_exists,not_and,exists_prop] using h

end
end Square.Jensen
