import StationaryPH.Forcing.InnerModel
import StationaryPH.Iteration.InternalGeneric

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {Q : Type u} [Preorder Q] {α β : Type}
private def listConj (F : β → Fml α) : List β → Fml α
  | [] => (⊥ : Fml α).not
  | i :: xs => F i ⊓ listConj F xs

private theorem realize_listConj {W : Set ZFSet.{u}} (a : α → W) (F : β → Fml α) (L : List β) :
    (listConj F L).Realize a ↔ ∀ i ∈ L, (F i).Realize a := by
  induction L with
  | nil => simp [listConj]
  | cons x xs ih => simp [listConj,ih]

private theorem holds_listConj (T : Set (Name Q)) (a : α → T) (F : β → Fml α) (L : List β) (q : Q) :
    Holds T (listConj F L) a q ↔ ∀ i ∈ L, Holds T (F i) a q := by
  induction L with
  | nil => simp [listConj,holds_not,show ∀ t : Q, ¬ Holds T (⊥ : Fml α) a t from fun _ => id]
  | cons x xs ih => simp [listConj,holds_inf,ih]

def finiteConj [Finite β] (F : β → Fml α) : Fml α :=
  letI := Fintype.ofFinite β
  listConj F Finset.univ.toList

theorem realize_finiteConj [Finite β] {W : Set ZFSet.{u}} (a : α → W) (F : β → Fml α) :
    (finiteConj F).Realize a ↔ ∀ i, (F i).Realize a := by
  classical
  simp [finiteConj,realize_listConj]

theorem holds_finiteConj [Finite β] (T : Set (Name Q)) (a : α → T) (F : β → Fml α) (q : Q) :
    Holds T (finiteConj F) a q ↔ ∀ i, Holds T (F i) a q := by
  classical
  simp [finiteConj,holds_listConj]

end
end Forcing.SetFormula

namespace Forcing.ForcedEmbedding
open Set FirstOrder Cardinal SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {Q P : Type u} [Preorder P] [Preorder Q] [OrderTop Q] {κ : Cardinal.{u}} {W : Set ZFSet.{u}}
variable {w : P → ZFSet.{u}} (j : ForcedEmbedding W κ Q ⊤)
variable {α β : Type} [Finite α] [Finite β]

theorem universal_finite_with (φ : Fml (α ⊕ β)) (a : α → W) (h : ∀ b : β → W, φ.Realize (Sum.elim a b))
    (b : β → j.T) : Holds j.T φ (Sum.elim (j.image ∘ a) b) ⊤ := by
  classical
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin α
  obtain ⟨k,⟨f⟩⟩ := Finite.exists_equiv_fin β
  let F := Sum.map e f
  let ψ := φ.relabel F
  have truth (z : Fin k → W) : ψ.Realize (Sum.elim (a ∘ e.symm) z) := by
    rw [show ψ = _ from rfl,Language.Formula.realize_relabel]
    convert h (z ∘ f) using 1
    funext i
    cases i <;> simp [F,Function.comp_def]
  let ρ := Sum.elim (j.image ∘ (a ∘ e.symm)) (b ∘ f.symm)
  have eq : ρ ∘ F = Sum.elim (j.image ∘ a) b := by funext i; cases i <;> simp [ρ,F,Function.comp_def]
  exact eq ▸ (holds_relabel φ F ρ ⊤).1 (j.universal_with ψ (a ∘ e.symm) truth (b ∘ f.symm))

abbrev TransferVars (α β : Type) := Fin 2 ⊕ (α ⊕ β)

abbrev sourceArgs (m : PosetIn W w) (a : α → internalNames W w) (b : β → W) : TransferVars α β → W :=
  Sum.elim ![⟨_,m.carrier⟩,⟨_,m.order⟩] (Sum.elim (fun i => ⟨(a i).1.code w,(a i).2⟩) b)

abbrev targetArgs (m : PosetIn W w) (a : α → j.T) (b : β → j.T) : TransferVars α β → j.T :=
  Sum.elim (j.image ∘ ![⟨_,m.carrier⟩,⟨_,m.order⟩]) (Sum.elim a b)

/-- Transfer of a formula with arbitrary names valid below the given condition. -/
theorem transfer_names (m : PosetIn W w) (φ : Fml (TransferVars α β))
    (src : ∀ (x : α → internalNames W w) (y : β → W), φ.Realize (sourceArgs m x y))
    (a : α → j.T) (b : β → j.T) (s : Q)
    (valid : ∀ i, j.InnerName (j.image ⟨_,m.carrier⟩) (a i) s) : Holds j.T φ (j.targetArgs m a b) s := by
  let ρ : Fin 2 → W := ![⟨_,m.carrier⟩,⟨_,m.order⟩]
  let v (i : α) : Fin 2 → TransferVars α β := ![.inr (.inl i),.inl 0]
  let base := isName (0 : Fin 2) 1
  let F := finiteConj (fun i => base.relabel (v i))
  let φ' := F.imp φ
  have src' (z : α ⊕ β → W) : φ'.Realize (Sum.elim ρ z) := by
    intro val
    let η := Sum.elim ρ z
    have names : ∀ i : α, ∃ f : internalNames W w, (z (.inl i)).1 = f.1.code w := by
      intro i
      have h := (Language.Formula.realize_relabel ..).1 ((realize_finiteConj η _).1 val i)
      exact (realize_isName j.source m (η ∘ v i) 0 1 rfl).1 h
    choose f hf using names
    have eq : sourceArgs m f (z ∘ Sum.inr) = η := by
      funext k
      rcases k with i | i | i
      · rfl
      · exact Subtype.ext (hf i).symm
      · rfl
    change φ.Realize η
    rw [← eq]
    apply src
  have Fv : Holds j.T F (j.targetArgs m a b) s := by
    apply (holds_finiteConj ..).2
    intro i
    apply (holds_relabel base (v i) _ _).2
    have eq : (j.targetArgs m a b) ∘ v i = ![a i,j.image ⟨_,m.carrier⟩] := by funext k; fin_cases k <;> rfl
    exact eq ▸ valid i
  exact j.universal_finite_with φ' ρ src' (Sum.elim a b) s le_top Fv

end
end Forcing.ForcedEmbedding
