import StationaryPH.Forcing.Elementary
import StationaryPH.Forcing.FormulaTruth

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section

/-- The hypotheses of the forcing theorem for formulas with finitely many parameters. -/
structure FormulaGeneric {P : Type u} [Preorder P] (T : Set (Name P)) (G : Set P) : Prop where
  hereditary : HereditaryNames T
  atomic : AtomicGeneric T G
  deciders : ∀ n : ℕ, MeetsDeciders (Fin n) T G

namespace FormulaGeneric

variable {P R : Type u} [Preorder P] [Preorder R] {T : Set (Name P)} {S : Set (Name R)}
    {G : Set P} {H : Set R} (g : FormulaGeneric T G) (h : FormulaGeneric S H)

include g in
theorem truth {n : ℕ} (φ : Fml (Fin n)) (a : Fin n → T) :
    φ.Realize (interpret T G ∘ a) ↔ ∃ p ∈ G, Forces T φ a Fin.elim0 p := by
  exact (Language.Formula.boundedFormula_realize_eq_realize φ _ (interpret T G ∘ Fin.elim0)).symm.trans
    (realize_iff_forces g.hereditary g.atomic (g.deciders n) φ a Fin.elim0)

/-- The condition and name maps send ground forcing assertions to target forcing assertions. -/
def PreservesForcing (e : P → R) (j : T → S) : Prop :=
  ∀ {n} (φ : Fml (Fin n)) (a : Fin n → T) (p : P),
    Forces T φ a Fin.elim0 p → Forces S φ (j ∘ a) Fin.elim0 (e p)

variable {e : P → R} {j : T → S} (hg : ∀ p ∈ G, e p ∈ H) (hj : PreservesForcing e j)

include g h hg hj in
theorem preserves_realize {n : ℕ} (φ : Fml (Fin n)) (a : Fin n → T) :
    φ.Realize (interpret S H ∘ j ∘ a) ↔ φ.Realize (interpret T G ∘ a) := by
  have hp {n : ℕ} (ψ : Fml (Fin n)) (a : Fin n → T) (hr : ψ.Realize (interpret T G ∘ a)) :
      ψ.Realize (interpret S H ∘ j ∘ a) := by
    obtain ⟨p,hp,hf⟩ := (g.truth ψ a).1 hr
    exact (h.truth ψ (j ∘ a)).2 ⟨e p,hg p hp,hj ψ a p hf⟩
  exact ⟨fun ht => by
    by_contra hn
    exact (hp φ.not a hn) ht,hp φ a⟩

include g h hg hj in
theorem preserves_equal {a b : T} (hab : interpret T G a = interpret T G b) :
    interpret S H (j a) = interpret S H (j b) := by
  let v : Fin 2 → T := ![a,b]
  apply Subtype.ext
  exact (realize_isEq _ (0 : Fin 2) 1).1 ((g.preserves_realize h hg hj (isEq 0 1) v).2
    ((realize_isEq _ (0 : Fin 2) 1).2 (congrArg Subtype.val hab)))

private def representative (x : interpretations T G) : T := Classical.choose (interpret_surjective x)

omit [Preorder P] in
private theorem interpret_representative (x : interpretations T G) :
    interpret T G (representative x) = x := Classical.choose_spec (interpret_surjective x)

include g h hg hj in
/-- The elementary lift sends the interpretation of a name to the interpretation
of its image. -/
def lift : interpretations T G ↪ₑ[setLanguage] interpretations S H where
  toFun x := interpret S H (j (representative x))
  map_formula' := by
    intro n φ x
    let a := representative ∘ x
    have he : interpret T G ∘ a = x := funext fun i => interpret_representative (x i)
    exact (g.preserves_realize h hg hj φ a).trans (iff_of_eq (congrArg φ.Realize he))

theorem lift_interpret (a : T) : g.lift h hg hj (interpret T G a) = interpret S H (j a) := by
  exact g.preserves_equal h hg hj (interpret_representative (interpret T G a))

end FormulaGeneric

abbrev internalNames {P : Type u} (M : Set ZFSet.{u}) (w : P → ZFSet.{u}) :=
  {a : Name P | a.code w ∈ M}

def orderCode {P : Type u} [Preorder P] (w : P → ZFSet.{u}) : ZFSet.{u} :=
  subsetCode (prodCode w w) {p | p.1 ≤ p.2}

structure PosetIn {P : Type u} [Preorder P] (M : Set ZFSet.{u}) (w : P → ZFSet.{u}) : Prop where
  conditions : ∀ p, w p ∈ M
  carrier : ZFSet.range w ∈ M
  order : orderCode w ∈ M

def forcingParameters {P : Type u} [Preorder P] {M : Set ZFSet.{u}} {w : P → ZFSet.{u}}
    (m : PosetIn M w) {n : ℕ} (a : Fin n → internalNames M w) (p : P) : Fin n ⊕ Fin 3 → M :=
  Sum.elim (fun i => ⟨(a i).1.code w,(a i).2⟩) ![⟨w p,m.conditions p⟩,⟨ZFSet.range w,m.carrier⟩,⟨orderCode w,m.order⟩]

/-- A formula defining the forcing relation on name and condition codes,
with the underlying poset and its order as parameters. -/
def DefinesForcing {P : Type u} [Preorder P] {M : Set ZFSet.{u}} {w : P → ZFSet.{u}}
    (m : PosetIn M w) {n : ℕ} (φ : Fml (Fin n)) (ψ : Fml (Fin n ⊕ Fin 3)) : Prop :=
  ∀ (a : Fin n → internalNames M w) (p : P), ψ.Realize (forcingParameters m a p) ↔
    Forces (internalNames M w) φ a Fin.elim0 p

namespace PosetIn
variable {P R : Type u} [Preorder P] [Preorder R] {M N : Set ZFSet.{u}} {w : P → ZFSet.{u}} {uR : R → ZFSet.{u}}
    (m : PosetIn M w) (n : PosetIn N uR) (j : M ↪ₑ[setLanguage] N) (e : P → R)
    (name : internalNames M w → internalNames N uR)
    (hcond : ∀ p, (j ⟨w p,m.conditions p⟩).1 = uR (e p))
    (hname : ∀ a, (j ⟨a.1.code w,a.2⟩).1 = (name a).1.code uR)
    (hcarrier : (j ⟨ZFSet.range w,m.carrier⟩).1 = ZFSet.range uR)
    (horder : (j ⟨orderCode w,m.order⟩).1 = orderCode uR)
    (hdef : ∀ {k} (φ : Fml (Fin k)), ∃ ψ, DefinesForcing m φ ψ ∧ DefinesForcing n φ ψ)

include hcond hname hcarrier horder hdef in
theorem preservesForcing : FormulaGeneric.PreservesForcing e name := by
  intro k φ a p hf
  obtain ⟨ψ,hm,hn⟩ := hdef φ
  have he : j ∘ forcingParameters m a p = forcingParameters n (name ∘ a) (e p) := by
    funext i; apply Subtype.ext
    rcases i with i | i
    · exact hname (a i)
    · rcases i with ⟨_ | _ | _ | t,hi⟩
      · exact hcond p
      · exact hcarrier
      · exact horder
      · omega
  exact (hn _ _).1 (he ▸ (j.map_formula ψ _).2 ((hm a p).2 hf))

end PosetIn
end
end Forcing.SetFormula
