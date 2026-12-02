import StationaryPH.UltrapowerFormulas

namespace Forcing.SetFormula
open Set FirstOrder Filter Extraction.InternalSets
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {K : Type u} [LinearOrder K] {v : K → ZFSet.{u}}
    {U : NormalMUltrafilter M v} (N : TransitiveUltrapower U)

def target := Set.range N.val

def point (f : InternalFunction M v) : target N := ⟨N.val f,⟨f,rfl⟩⟩

theorem target_transitive : Transitive (target N) := by
  rintro x _ ⟨f,rfl⟩ h
  exact N.transitive h

private theorem term_apply {m n : ℕ} {I : Type*} {W : Set ZFSet.{u}}
    (F : I → W) (a : Fin m → I) (b : Fin n → I) (t : setLanguage.Term (Fin m ⊕ Fin n)) :
    t.realize (Sum.elim (F ∘ a) (F ∘ b)) = F (Sum.elim a b (varOf t)) := by
  rw [realize_term]; cases varOf t <;> rfl

private def lastVariable {m n : ℕ} : Fin m ⊕ Fin (n+1) → Unit ⊕ (Fin m ⊕ Fin n) :=
  Sum.elim (fun i => Sum.inr (Sum.inl i)) (Fin.lastCases (Sum.inl ()) (fun i => Sum.inr (Sum.inr i)))

private theorem realize_last {W : Set ZFSet.{u}} {m n : ℕ} (φ : setLanguage.BoundedFormula (Fin m) (n+1))
    (a : Fin m → W) (b : Fin n → W) (y : W) :
    (φ.toFormula.relabel lastVariable).Realize (Sum.elim (fun _ => y) (Sum.elim a b)) ↔
      φ.Realize a (Fin.snoc b y) := by
  rw [Language.Formula.realize_relabel,Language.BoundedFormula.realize_toFormula]
  have he : ((Sum.elim (fun _ : Unit => y) (Sum.elim a b)) ∘ lastVariable) ∘ Sum.inr = Fin.snoc b y := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [lastVariable]
  rw [he]; rfl

variable (M₀ : ZFCMinus M) (ops : SeparationReplacement M) (hK : ZFSet.range v ∈ M) (hv : Function.Injective v)

private abbrev evalAt (ops : SeparationReplacement M) (x : K) (f : InternalFunction M v) : M := atPoint ops f x

omit [LinearOrder K] in
include M₀ hK hv in
private theorem truth_bounds {m n : ℕ} (φ : setLanguage.BoundedFormula (Fin m) n)
    (a : Fin m → InternalFunction M v) (b : Fin n → InternalFunction M v) :
    subsetCode v {x | φ.Realize (evalAt ops x ∘ a) (evalAt ops x ∘ b)} ∈ M := by
  have H := truthSet M₀ ops hK hv φ.toFormula (Sum.elim a b)
  simpa only [Language.BoundedFormula.realize_toFormula] using H

include M₀ hK hv in
/-- Łoś's theorem for the functions in M and the M-ultrafilter U. -/
theorem los {m n : ℕ} (φ : setLanguage.BoundedFormula (Fin m) n)
    (a : Fin m → InternalFunction M v) (b : Fin n → InternalFunction M v) :
    φ.Realize (point N ∘ a) (point N ∘ b) ↔ ∀ᶠ x in U.filter, φ.Realize (evalAt ops x ∘ a) (evalAt ops x ∘ b) := by
  letI := U.proper
  induction φ with
  | falsum => exact ⟨False.elim,fun h => h.exists.choose_spec⟩
  | equal s t =>
    simp only [Language.BoundedFormula.Realize,term_apply,Subtype.ext_iff]
    exact N.eq_iff _ _
  | rel r t =>
    cases r
    change ((t 0).realize (Sum.elim (point N ∘ a) (point N ∘ b))).1 ∈
      ((t 1).realize (Sum.elim (point N ∘ a) (point N ∘ b))).1 ↔
      ∀ᶠ x in U.filter, ((t 0).realize (Sum.elim (evalAt ops x ∘ a) (evalAt ops x ∘ b))).1 ∈
        ((t 1).realize (Sum.elim (evalAt ops x ∘ a) (evalAt ops x ∘ b))).1
    simp only [term_apply]
    exact N.mem_iff _ _
  | imp φ ψ ih jh =>
    simp only [Language.BoundedFormula.Realize,ih b,jh b]
    constructor
    · intro H
      rcases U.decide _ (truth_bounds M₀ ops hK hv φ a b) with h | h
      · exact (H h).mono fun _ hψ _ => hψ
      · have hn : ∀ᶠ x in U.filter, ¬ φ.Realize (evalAt ops x ∘ a) (evalAt ops x ∘ b) := h
        exact hn.mono fun _ hφ h => (hφ h).elim
    · exact fun H hφ => hφ.mp H
  | @all n φ ih =>
    change (∀ y : target N, φ.Realize (point N ∘ a) (Fin.snoc (point N ∘ b) y)) ↔
      ∀ᶠ x in U.filter, ∀ y : M, φ.Realize (evalAt ops x ∘ a) (Fin.snoc (evalAt ops x ∘ b) y)
    have H (g : InternalFunction M v) := ih (Fin.snoc b g)
    simp only [Fin.comp_snoc] at H
    constructor
    · intro h
      rcases U.decide _ (truth_bounds M₀ ops hK hv (.all φ) a b) with hlarge | hlarge
      · exact hlarge
      · have hn : ∀ᶠ x in U.filter, ∃ y : M, ¬ φ.Realize (evalAt ops x ∘ a) (Fin.snoc (evalAt ops x ∘ b) y) :=
          (show ∀ᶠ x in U.filter, ¬ ∀ y : M, φ.Realize (evalAt ops x ∘ a) (Fin.snoc (evalAt ops x ∘ b) y) from hlarge).mono
            fun _ h => not_forall.1 h
        obtain ⟨g,hg⟩ := skolem M₀ ops hK hv (φ.toFormula.relabel lastVariable).not (Sum.elim a b)
        have hneg : ∀ᶠ x in U.filter, ¬φ.Realize (evalAt ops x ∘ a) (Fin.snoc (evalAt ops x ∘ b) (evalAt ops x g)) := by
          apply hn.mono
          rintro x ⟨y,hy⟩
          have E : (fun i => atPoint ops (Sum.elim a b i) x) = Sum.elim (evalAt ops x ∘ a) (evalAt ops x ∘ b) := by
            funext s; cases s <;> rfl
          have hg' := hg x
          rw [E] at hg'
          simp only [Language.Formula.realize_not,realize_last] at hg'
          exact hg' ⟨y,hy⟩
        obtain ⟨_,hp,hn'⟩ := (((H g).1 (h _)).and hneg).exists
        exact (hn' hp).elim
    · rintro h ⟨_,g,rfl⟩
      exact (H g).2 (h.mono fun x hx => hx (evalAt ops x g))

/-- The diagonal map of the internal ultrapower is elementary. -/
def elementaryEmbedding : M ↪ₑ[setLanguage] target N where
  toFun x := point N (TransitiveUltrapower.const ops hK x.1 x.2)
  map_formula' := by
    intro m φ x
    let a (i : Fin m) := TransitiveUltrapower.const ops hK (x i).1 (x i).2
    have h := los N M₀ ops hK hv φ a (Fin.elim0 : Fin 0 → InternalFunction M v)
    letI := U.proper
    change Language.Formula.Realize φ (point N ∘ a) ↔ Language.Formula.Realize φ x
    have hπ (z : K) : evalAt ops z ∘ a = x := rfl
    rw [← Language.Formula.boundedFormula_realize_eq_realize φ (point N ∘ a) (point N ∘ Fin.elim0),h]
    simp only [hπ,Language.Formula.boundedFormula_realize_eq_realize,eventually_const]

@[simp] theorem elementaryEmbedding_val (a : M) :
    (elementaryEmbedding N M₀ ops hK hv a).1 = N.j ops hK a.1 a.2 := rfl

end
end Forcing.SetFormula
