import StationaryPH.Forcing.BooleanSeedIdeal
import StationaryPH.Forcing.IndexNames

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {R : Type u} [Preorder R] [OrderTop R] {w : R → ZFSet.{u}}
    {α β : Type} (m : PosetIn M w) (modM : ZFCMinus M) (hw : Function.Injective w)

/-- The last free variable of the forced formula is the check name of x. -/
def checkForcing (φ : Fml (α ⊕ Unit)) (x d o t p : β) (a : α → β) : Fml β :=
  exSets fun i c => isCheck (i x) c (i t) ⊓ forcingFormula φ (Sum.elim (i ∘ a) (fun _ => c)) Fin.elim0 (i d) (i o) (i p)

include hw in
theorem realize_checkForcing (φ : Fml (α ⊕ Unit)) (x d o t p : β) (a : α → β) (ρ : β → M)
    (an : α → internalNames M w) (q : R)
    (hd : (ρ d).1 = ZFSet.range w) (ho : (ρ o).1 = orderCode w) (ht : (ρ t).1 = w ⊤)
    (hp : (ρ p).1 = w q) (ha : ∀ i, (ρ (a i)).1 = (an i).1.code w) :
    (checkForcing φ x d o t p a).Realize ρ ↔ Holds (internalNames M w) φ (addArg an (m.checkInternal modM (ρ x))) q := by
  rw [checkForcing,realize_exSets]
  let z := m.checkInternal modM (ρ x)
  have H (c : M) (hc : c.1 = z.1.code w) := realize_forcingFormula hw modM m φ (extend ρ c)
    (Sum.elim (Sum.inl ∘ a) (fun _ : Unit => Sum.inr ())) Fin.elim0 (.inl d) (.inl o) (.inl p) hd ho (addArg an z)
    Fin.elim0 q (fun i => by rcases i with i | ⟨⟩; exact ha i; exact hc) (fun i => i.elim0) hp
  simp only [Language.Formula.realize_inf]
  constructor
  · rintro ⟨c,hc,h⟩
    exact (H c ((realize_isCheck_iff modM (extend ρ c) (.inl x) (.inr ()) (.inl t) w ht).1 hc)).1 h
  · intro h
    let c : M := ⟨z.1.code w,z.2⟩
    exact ⟨c,(realize_isCheck_iff modM (extend ρ c) (.inl x) (.inr ()) (.inl t) w ht).2 rfl,(H c rfl).2 h⟩

abbrev checkArgs (a : α → internalNames M w) (D : M) : α ⊕ Fin 4 → M :=
  Sum.elim (fun i => ⟨(a i).1.code w,(a i).2⟩)
    ![⟨ZFSet.range w,m.carrier⟩,⟨orderCode w,m.order⟩,⟨w ⊤,m.conditions ⊤⟩,D]

include hw in
/-- The conditions forcing the formula at some checked element of D form a ground set. -/
theorem checkedWitnesses_mem (φ : Fml (α ⊕ Unit)) (a : α → internalNames M w) (D : M) :
    subsetCode w {q | ∃ x : M, x.1 ∈ D.1 ∧ Holds (internalNames M w) φ (addArg a (m.checkInternal modM x)) q} ∈ M := by
  let env := checkArgs m a D
  let φ' : Fml (Unit ⊕ (α ⊕ Fin 4)) := exIn (.inr (.inr 3)) fun i x =>
    checkForcing φ x (i (.inr (.inr 0))) (i (.inr (.inr 1))) (i (.inr (.inr 2))) (i (.inl ())) (fun j => i (.inr (.inl j)))
  apply m.subset_mem_of_formula modM φ' env
  intro p
  let ρ := Sum.elim (fun _ : Unit => (⟨w p,m.conditions p⟩ : M)) env
  change φ'.Realize ρ ↔ _
  rw [show φ' = _ from rfl,realize_exIn modM.transitive]
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨_,hx,(realize_checkForcing m modM hw φ _ _ _ _ _ _ _ a p rfl rfl rfl rfl (fun _ => rfl)).1 h⟩
  · rintro ⟨x,hx,h⟩
    refine ⟨x.1,hx,?_⟩
    exact (realize_checkForcing m modM hw φ _ _ _ _ _ _ (extend ρ x) a p rfl rfl rfl rfl (fun _ => rfl)).2 h

end
end Forcing.SetFormula
