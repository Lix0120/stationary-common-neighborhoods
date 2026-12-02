import StationaryPH.Forcing.NameBound
import StationaryPH.Forcing.SetOperations

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {K : Type u} [LinearOrder K] [WellFoundedLT K]
variable {α δ : Type}

abbrev hereditarySets (M : Set ZFSet.{u}) (K : Type u) [LinearOrder K] [WellFoundedLT K] :=
  {x | Hereditary M (ordinalValue (K := K)) x}

local notation "v" => (ordinalValue (K := K))
local notation "D" => ZFSet.range v

theorem hereditarySets_subset (modM : ZFCMinus M) : hereditarySets M K ⊆ M := by
  intro x hx
  obtain ⟨t,ht,_,h,_⟩ := (hereditary_iff modM.separationReplacement.toSetOperations).1 hx
  exact modM.transitive ht h

theorem hereditarySets_transitive : Transitive (hereditarySets M K) := by
  rintro x y ⟨S,hS,f,hinj,hgraph,⟨i,rfl⟩,htrans⟩ hx
  exact ⟨S,hS,f,hinj,hgraph,htrans i x hx,htrans⟩

/-- The values indexed by d form a transitive set containing x. -/
def EnumeratesHull (d g x : ZFSet.{u}) : Prop :=
  (∃ i ∈ d, valueAt g i = x) ∧ ∀ i ∈ d, ∀ z ∈ valueAt g i, ∃ j ∈ d, valueAt g j = z

def enumeratesHullF (d g x : α) : Fml α :=
  (exIn d fun l i => isValue (l x) (l g) i) ⊓
    (allIn d fun l i => allSets fun m a => (isValue a (m (l g)) (m i)).imp
      (allIn a fun n z => exIn (n (m (l d))) fun o j => isValue (o z) (o (n (m (l g)))) j))

theorem realize_enumeratesHullF (modM : ZFCMinus M) (ρ : α → M) (d g x : α) :
    (enumeratesHullF d g x).Realize ρ ↔ EnumeratesHull (ρ d).1 (ρ g).1 (ρ x).1 := by
  simp only [enumeratesHullF,realize_exIn modM.transitive,Language.Formula.realize_inf,realize_isValue modM.transitive,
    realize_allIn modM.transitive,realize_allSets,Language.Formula.realize_imp,
    extend,Sum.elim_inr,Sum.elim_inl,exists_prop,EnumeratesHull]
  apply and_congr (exists_congr fun i => and_congr_right fun _ => eq_comm)
  constructor
  · intro H i hi z hz
    have h := H i hi ⟨_,valueAt_mem_model modM.separationReplacement (ρ g).2 (modM.transitive (ρ d).2 hi)⟩ rfl z hz
    exact h.imp fun _ ⟨hj,he⟩ => ⟨hj,he.symm⟩
  · rintro H i hi ⟨y,hy⟩ rfl z hz
    exact (H i hi z hz).imp fun _ ⟨hj,he⟩ => ⟨hj,he.symm⟩

theorem hereditary_iff_enumeratesHull (modM : ZFCMinus M) (hd : D ∈ M) (x : ZFSet.{u}) :
    Hereditary M v x ↔ ∃ g : M, EnumeratesHull D g.1 x := by
  constructor
  · rintro ⟨S,_,f,_,hg,⟨a,rfl⟩,ht⟩
    let w (i : S) := v i.1
    let g := graph w f
    have hw : Function.Injective w := ordinalValue_injective.comp Subtype.val_injective
    refine ⟨⟨g,hg⟩,⟨w a,ZFSet.mem_range.2 ⟨a.1,rfl⟩,valueAt_graph hw a⟩,?_⟩
    intro i _ z hz
    obtain ⟨y,hy,hz⟩ := ZFSet.mem_sUnion.1 hz
    obtain ⟨b,_,rfl⟩ := pair_mem_graph.1 (mem_sectionAt.1 hy : ZFSet.pair i y ∈ g)
    obtain ⟨c,rfl⟩ := ht b z hz
    exact ⟨w c,ZFSet.mem_range.2 ⟨c.1,rfl⟩,valueAt_graph hw c⟩
  · rintro ⟨g,⟨i,hi,he⟩,ht⟩
    let f (k : K) := valueAt g.1 (v k)
    let E : Enumeration M v f := ⟨Function.Embedding.refl _,
      modM.termImage_mem hd (Term.pair .input (.app (.param g.2) .input))⟩
    apply E.hereditary modM x
    · obtain ⟨a,rfl⟩ := ZFSet.mem_range.1 hi; exact ⟨a,he⟩
    · intro a z hz
      obtain ⟨j,hj,he⟩ := ht (v a) (ZFSet.mem_range.2 ⟨a,rfl⟩) z hz
      obtain ⟨b,rfl⟩ := ZFSet.mem_range.1 hj; exact ⟨b,he⟩

def isHereditary (d x : α) : Fml α := exSets fun i g => enumeratesHullF (i d) g (i x)

theorem realize_isHereditary (modM : ZFCMinus M) (ρ : α → M) (d x : α) (hd : (ρ d).1 = D) :
    (isHereditary d x).Realize ρ ↔ Hereditary M v (ρ x).1 := by
  rw [isHereditary,realize_exSets,hereditary_iff_enumeratesHull modM (hd ▸ (ρ d).2)]
  exact exists_congr fun g => (realize_enumeratesHullF modM _ _ _ _).trans (by simp [extend,hd])

/-- Relativize the quantifiers of a membership formula to the hereditary sets. -/
def hereditaryFormula : ∀ {n}, setLanguage.BoundedFormula δ n → ∀ {α : Type},
    (δ → α) → (Fin n → α) → α → Fml α
  | _, .falsum, _, _, _, _ => ⊥
  | _, .equal s t, _, a, b, _ => isEq (Sum.elim a b (varOf s)) (Sum.elim a b (varOf t))
  | _, .rel .mem ts, _, a, b, _ => isMem (Sum.elim a b (varOf (ts 0))) (Sum.elim a b (varOf (ts 1)))
  | _, .imp φ ψ, _, a, b, d => (hereditaryFormula φ a b d).imp (hereditaryFormula ψ a b d)
  | _, .all φ, _, a, b, d => allSets fun l z =>
    (isHereditary (l d) z).imp (hereditaryFormula φ (l ∘ a) (Fin.snoc (l ∘ b) z) (l d))

private theorem hereditary_term {n} (ρ : α → M) (a : δ → α) (b : Fin n → α)
    (ys : δ → hereditarySets M K) (zs : Fin n → hereditarySets M K)
    (ha : ∀ i, (ρ (a i)).1 = (ys i).1) (hb : ∀ i, (ρ (b i)).1 = (zs i).1)
    (t : setLanguage.Term (δ ⊕ Fin n)) :
    (ρ (Sum.elim a b (varOf t))).1 = (t.realize (Sum.elim ys zs)).1 := by
  rw [realize_term]
  rcases varOf t with i | i
  exacts [ha i,hb i]

theorem realize_hereditaryFormula (modM : ZFCMinus M) {n} (φ : setLanguage.BoundedFormula δ n)
    (ρ : α → M) (a : δ → α) (b : Fin n → α) (d : α) (hd : (ρ d).1 = D)
    (ys : δ → hereditarySets M K) (zs : Fin n → hereditarySets M K)
    (ha : ∀ i, (ρ (a i)).1 = (ys i).1) (hb : ∀ i, (ρ (b i)).1 = (zs i).1) :
    (hereditaryFormula φ a b d).Realize ρ ↔ φ.Realize ys zs := by
  induction φ generalizing α with
  | falsum => rfl
  | equal s t =>
    rw [hereditaryFormula,realize_isEq]
    rw [hereditary_term ρ a b ys zs ha hb s,hereditary_term ρ a b ys zs ha hb t]
    exact Subtype.val_inj
  | rel R ts => cases R; rw [hereditaryFormula,realize_isMem,hereditary_term ρ a b ys zs ha hb,hereditary_term ρ a b ys zs ha hb]; rfl
  | imp φ ψ ih jh =>
    rw [hereditaryFormula,Language.Formula.realize_imp,Language.BoundedFormula.realize_imp]
    exact imp_congr (ih ρ a b d hd zs ha hb) (jh ρ a b d hd zs ha hb)
  | @all n φ ih =>
    rw [hereditaryFormula,realize_allSets]
    simp only [Language.Formula.realize_imp]
    change (∀ x : M, _ → _) ↔ ∀ y : hereditarySets M K, _
    have IH (x : M) (y : hereditarySets M K) (he : x.1 = y.1) :=
      ih (extend ρ x) (Sum.inl ∘ a) (Fin.snoc (Sum.inl ∘ b) (.inr ())) (.inl d) hd (Fin.snoc zs y) ha
        (fun i => Fin.lastCases (by simpa only [Fin.snoc_last] using he)
          (fun j => by simpa only [Fin.snoc_castSucc] using hb j) i)
    constructor
    · intro H y
      let x : M := ⟨y.1,hereditarySets_subset modM y.2⟩
      exact (IH x y rfl).1 (H x ((realize_isHereditary modM (extend ρ x) (.inl d) (.inr ()) hd).2 y.2))
    · intro H x hx
      let y : hereditarySets M K := ⟨x.1,(realize_isHereditary modM (extend ρ x) (.inl d) (.inr ()) hd).1 hx⟩
      exact (IH x y rfl).2 (H y)

end
end Forcing.SetFormula
