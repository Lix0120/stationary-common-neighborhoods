import StationaryPH.Forcing.Definability

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {P : Type u} [Preorder P] {M : Set ZFSet.{u}} {w : P → ZFSet.{u}}
variable {δ : Type} {n : ℕ}

private abbrev Params (δ : Type) (n : ℕ) := (δ ⊕ Fin n) ⊕ Bool
private abbrev args (a : δ → internalNames M w) (bs : Fin n → internalNames M w) (m : PosetIn M w) :
    Params δ n → M := Sum.elim (Sum.elim (fun i => ⟨(a i).1.code w,(a i).2⟩) (fun i => ⟨(bs i).1.code w,(bs i).2⟩))
      (Bool.rec ⟨orderCode w,m.order⟩ ⟨ZFSet.range w,m.carrier⟩)

private abbrev vvar (i : δ) : Unit ⊕ Params δ n := .inr (.inl (.inl i))
private abbrev bvar (i : Fin n) : Unit ⊕ Params δ n := .inr (.inl (.inr i))
private abbrev dom : Unit ⊕ Params δ n := .inr (.inr true)
private abbrev ord : Unit ⊕ Params δ n := .inr (.inr false)
private abbrev cond : Unit ⊕ Params δ n := .inl ()

theorem PosetIn.impDeciders_mem (m : PosetIn M w) (hw : Function.Injective w) (modM : ZFCMinus M)
    (φ ψ : setLanguage.BoundedFormula δ n) (a : δ → internalNames M w) (bs : Fin n → internalNames M w) :
    subsetCode w (impDeciders φ ψ a bs) ∈ M := by
  let F (χ : setLanguage.BoundedFormula δ n) := forcingFormula χ vvar bvar dom ord cond
  apply m.subset_mem_of_formula modM (F (.imp φ ψ) ⊔ (F φ ⊓ F ψ.not)) (args a bs m)
  intro p
  have H (χ : setLanguage.BoundedFormula δ n) := realize_forcingFormula hw modM m χ
    (Sum.elim (fun _ : Unit => (⟨w p,m.conditions p⟩ : M)) (args a bs m)) vvar bvar dom ord cond
    rfl rfl a bs p (fun _ => rfl) (fun _ => rfl) rfl
  exact Language.Formula.realize_sup.trans (or_congr (H _) (Language.Formula.realize_inf.trans (and_congr (H _) (H _))))

theorem PosetIn.allDeciders_mem (m : PosetIn M w) (hw : Function.Injective w) (modM : ZFCMinus M)
    (φ : setLanguage.BoundedFormula δ (n+1)) (a : δ → internalNames M w) (bs : Fin n → internalNames M w) :
    subsetCode w (allDeciders φ a bs) ∈ M := by
  let ψ : Fml (Unit ⊕ Params δ n) := forcingFormula (.all φ) vvar bvar dom ord cond ⊔ exSets fun i y =>
    isName y (i dom) ⊓ forcingFormula φ.not (i ∘ vvar) (Fin.snoc (i ∘ bvar) y) (i dom) (i ord) (i cond)
  apply m.subset_mem_of_formula modM ψ (args a bs m)
  intro p
  let ρ : Unit ⊕ Params δ n → M := Sum.elim (fun _ => ⟨w p,m.conditions p⟩) (args a bs m)
  change ψ.Realize ρ ↔ _
  rw [show ψ = _ from rfl,Language.Formula.realize_sup,realize_exSets]
  apply or_congr (realize_forcingFormula hw modM m (.all φ) ρ vvar bvar dom ord cond rfl rfl a bs p
    (fun _ => rfl) (fun _ => rfl) rfl)
  have H (c : M) (b : internalNames M w) (he : c.1 = b.1.code w) := realize_forcingFormula hw modM m φ.not
    (extend ρ c) (Sum.inl ∘ vvar) (Fin.snoc (Sum.inl ∘ bvar) (Sum.inr ())) (Sum.inl dom) (Sum.inl ord)
    (Sum.inl cond) rfl rfl a (Fin.snoc bs b) p (fun _ => rfl)
    (fun i => Fin.lastCases (by simpa only [Fin.snoc_last] using he) (fun j => by simp only [Fin.snoc_castSucc]; rfl) i) rfl
  simp only [Language.Formula.realize_inf]
  constructor
  · rintro ⟨c,hc,h⟩
    obtain ⟨b,he⟩ := (realize_isName modM m (extend ρ c) (.inr ()) (.inl dom) rfl).1 hc
    exact ⟨b,(H c b he).1 h⟩
  · rintro ⟨b,hb⟩
    let c : M := ⟨b.1.code w,b.2⟩
    exact ⟨c,(realize_isName modM m (extend ρ c) (.inr ()) (.inl dom) rfl).2 ⟨b,rfl⟩,(H c b rfl).2 hb⟩

/-- A filter generic over a transitive model of ZFC⁻ meets the deciding sets of all formulas. -/
theorem PosetIn.formulaGeneric (m : PosetIn M w) (hw : Function.Injective w) (modM : ZFCMinus M)
    {G : Set P} (gen : GenericOver M w G) : FormulaGeneric (internalNames M w) G := by
  have h := m.atomicDefinability modM hw
  refine ⟨hereditaryNames_of_transitive M w modM.transitive,gen.atomicGeneric h.mem h.eq,fun _ => ⟨?_,?_⟩⟩
  · intro n φ ψ a bs
    exact gen.meets _ (m.impDeciders_mem hw modM φ ψ a bs) (impDeciders_dense φ ψ a bs)
  · intro n φ a bs
    exact gen.meets _ (m.allDeciders_mem hw modM φ a bs) (allDeciders_dense φ a bs)

/-- The forcing theorem for arbitrary set-language formulas over a transitive
model of ZFC without Power Set, with Collection. -/
theorem PosetIn.forcingTheorem (m : PosetIn M w) (hw : Function.Injective w) (modM : ZFCMinus M)
    {G : Set P} (gen : GenericOver M w G) (φ : setLanguage.BoundedFormula δ n)
    (a : δ → internalNames M w) (bs : Fin n → internalNames M w) :
    φ.Realize (interpret _ G ∘ a) (interpret _ G ∘ bs) ↔ ∃ p ∈ G, Forces (internalNames M w) φ a bs p :=
  generic_truth modM.transitive gen (m.atomicDefinability modM hw)
    (fun _ _ a bs => m.impDeciders_mem hw modM _ _ a bs)
    (fun _ a bs => m.allDeciders_mem hw modM _ a bs) φ a bs

end
end Forcing.SetFormula
