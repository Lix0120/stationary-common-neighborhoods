import StationaryPH.Forcing.AtomicDeciders
import StationaryPH.Forcing.WeakModelNames

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {P : Type u} [Preorder P] {M : Set ZFSet.{u}} {w : P → ZFSet.{u}}
variable {δ α : Type}

/-- A name lies in a set of names closed under subnames. -/
def isName (a d : α) : Fml α := exSets fun i f => isMem (i a) f ⊓ isNameFamily f (i d)

theorem realize_isName (modM : ZFCMinus M) (m : PosetIn M w) (ρ : α → M) (a d : α)
    (hd : (ρ d).1 = ZFSet.range w) :
    (isName a d).Realize ρ ↔ ∃ b : internalNames M w, (ρ a).1 = b.1.code w := by
  simp only [isName,realize_exSets,Language.Formula.realize_inf,realize_isMem,
    realize_isNameFamily modM.transitive,extend,Sum.elim_inl,Sum.elim_inr,hd]
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨b,hb⟩ := exists_code_of_nameFamily w h hf
    exact ⟨⟨b,show b.code w ∈ M by rw [hb]; exact (ρ a).2⟩,hb.symm⟩
  · rintro ⟨b,he⟩
    obtain ⟨f,hb,h⟩ := modM.nameFamily w m.carrier b.1 b.2
    exact ⟨f,he ▸ hb,h⟩

/-- Translate a membership formula into the formula defining its forcing relation.
The same translation is used in the source and target of an elementary embedding. -/
def forcingFormula : ∀ {n}, setLanguage.BoundedFormula δ n → ∀ {α : Type},
    (δ → α) → (Fin n → α) → α → α → α → Fml α
  | _, .falsum, _, _, _, _, _, _ => ⊥
  | _, .equal s t, _, v, xs, d, o, p =>
    EqualityFormula.eqF d o (Sum.elim v xs (varOf s)) (Sum.elim v xs (varOf t)) p
  | _, .rel .mem terms, _, v, xs, d, o, p =>
    memF d o (Sum.elim v xs (varOf (terms 0))) (Sum.elim v xs (varOf (terms 1))) p
  | _, .imp φ ψ, _, v, xs, d, o, p => allBelow d o p fun i q =>
    (forcingFormula φ (i ∘ v) (i ∘ xs) (i d) (i o) q).imp
      (forcingFormula ψ (i ∘ v) (i ∘ xs) (i d) (i o) q)
  | _, .all φ, _, v, xs, d, o, p => allSets fun i b =>
    (isName b (i d)).imp (forcingFormula φ (i ∘ v) (Fin.snoc (i ∘ xs) b) (i d) (i o) (i p))

omit [Preorder P] in
/-- The images of all free and bound variables under an assignment are the indicated name codes. -/
private theorem term_code {n} (v : δ → α) (xs : Fin n → α) (ρ : α → M)
    (a : δ → internalNames M w) (bs : Fin n → internalNames M w)
    (ha : ∀ i, (ρ (v i)).1 = (a i).1.code w) (hb : ∀ i, (ρ (xs i)).1 = (bs i).1.code w)
    (t : setLanguage.Term (δ ⊕ Fin n)) :
    (ρ (Sum.elim v xs (varOf t))).1 = (nameOf a bs t).code w := by
  unfold nameOf
  rcases varOf t with i | i
  exacts [ha i,hb i]

theorem realize_forcingFormula (hw : Function.Injective w) (modM : ZFCMinus M) (m : PosetIn M w)
    {n} (φ : setLanguage.BoundedFormula δ n) {α : Type} (ρ : α → M)
    (v : δ → α) (xs : Fin n → α) (d o t : α)
    (hd : (ρ d).1 = ZFSet.range w) (ho : (ρ o).1 = orderCode w)
    (a : δ → internalNames M w) (bs : Fin n → internalNames M w) (p : P)
    (ha : ∀ i, (ρ (v i)).1 = (a i).1.code w) (hb : ∀ i, (ρ (xs i)).1 = (bs i).1.code w) (hp : (ρ t).1 = w p) :
    (forcingFormula φ v xs d o t).Realize ρ ↔ Forces (internalNames M w) φ a bs p := by
  induction φ generalizing α p a with
  | falsum => rfl
  | equal s u =>
    exact EqualityFormula.realize_eqF hw modM m ρ _ _ _ _ _ hd ho _ _ p
      (term_code v xs ρ a bs ha hb s) (term_code v xs ρ a bs ha hb u) hp
  | rel R terms =>
    cases R
    exact realize_memF hw modM m ρ _ _ _ _ _ hd ho _ _ p
      (term_code v xs ρ a bs ha hb (terms 0)) (term_code v xs ρ a bs ha hb (terms 1)) hp
  | imp φ ψ ih jh =>
    rw [forcingFormula,realize_allBelow hw modM m ρ d o t p hd ho hp]
    apply forall_congr'; intro q; apply forall_congr'; intro _
    rw [Language.Formula.realize_imp]
    exact imp_congr (ih (extend ρ ⟨w q,m.conditions q⟩) (Sum.inl ∘ v) (Sum.inl ∘ xs) (.inl d) (.inl o) (.inr ()) hd ho a bs q ha hb rfl)
      (jh (extend ρ ⟨w q,m.conditions q⟩) (Sum.inl ∘ v) (Sum.inl ∘ xs) (.inl d) (.inl o) (.inr ()) hd ho a bs q ha hb rfl)
  | @all n φ ih =>
    rw [forcingFormula,realize_allSets]
    simp only [Language.Formula.realize_imp]
    have hI (c : M) (b : internalNames M w) (he : c.1 = b.1.code w) :=
      ih (extend ρ c) (Sum.inl ∘ v) (Fin.snoc (Sum.inl ∘ xs) (Sum.inr ())) (Sum.inl d)
        (Sum.inl o) (Sum.inl t) hd ho a (Fin.snoc bs b) p ha
        (fun i => Fin.lastCases (by simpa only [Fin.snoc_last] using he)
          (fun j => by simpa only [Fin.snoc_castSucc] using hb j) i) hp
    constructor
    · intro H b
      let c : M := ⟨b.1.code w,b.2⟩
      exact (hI c b rfl).1 (H c ((realize_isName modM m (extend ρ c) (.inr ()) (.inl d) hd).2 ⟨b,rfl⟩))
    · intro H c hc
      obtain ⟨b,he⟩ := (realize_isName modM m (extend ρ c) (.inr ()) (.inl d) hd).1 hc
      exact (hI c b he).2 (H b)

/-- The definability lemma with the parameters used in `DefinesForcing`. -/
def forcingDefinition {n : ℕ} (φ : Fml (Fin n)) : Fml (Fin n ⊕ Fin 3) :=
  forcingFormula φ Sum.inl Fin.elim0 (Sum.inr 1) (Sum.inr 2) (Sum.inr 0)

theorem PosetIn.definesForcing (m : PosetIn M w) (hw : Function.Injective w) (modM : ZFCMinus M)
    {n : ℕ} (φ : Fml (Fin n)) : DefinesForcing m φ (forcingDefinition φ) := by
  intro a p
  exact realize_forcingFormula hw modM m φ (forcingParameters m a p) _ _ _ _ _ rfl rfl a Fin.elim0 p
    (fun _ => rfl) (fun i => i.elim0) rfl

end
end Forcing.SetFormula
