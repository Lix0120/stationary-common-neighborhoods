import StationaryPH.Forcing.NamedModel

namespace Forcing.SetFormula
open Set FirstOrder
universe u
noncomputable section
variable {Q : Type u} [Preorder Q] {α : Type} {n : ℕ}

theorem forcesIn_mono (D : Name Q) (φ : setLanguage.BoundedFormula α n) (a : α → Name Q) (b : Fin n → Name Q)
    {p q : Q} (le : q ≤ p) (h : ForcesIn D φ a b p) : ForcesIn D φ a b q := by
  cases φ with
  | falsum => exact h
  | equal => exact Name.forcesEq_mono le h
  | rel R => cases R; exact Name.forcesMem_mono le h
  | imp => exact fun _ hr => h _ (hr.trans le)
  | all => exact fun _ hr => h _ (hr.trans le)

theorem forcesIn_of_dense (D : Name Q) (φ : setLanguage.BoundedFormula α n) (a : α → Name Q) (b : Fin n → Name Q)
    (p : Q) (dense : ∀ q ≤ p, ∃ r ≤ q, ForcesIn D φ a b r) : ForcesIn D φ a b p := by
  induction φ generalizing p with
  | falsum => obtain ⟨_,_,bad⟩ := dense p le_rfl; exact bad
  | equal => exact Name.forcesEq_of_dense dense
  | rel R => cases R; exact Name.forcesMem_of_dense dense
  | imp φ ψ _ ih =>
    intro q hq h
    apply ih
    intro t ht
    obtain ⟨r,hr,hh⟩ := dense t (ht.trans hq)
    exact ⟨r,hr,hh r le_rfl (forcesIn_mono _ φ _ _ (hr.trans ht) h)⟩
  | all φ ih =>
    intro q hq x hx
    apply ih
    intro t ht
    obtain ⟨r,hr,hh⟩ := dense t (ht.trans hq)
    exact ⟨r,hr,hh r le_rfl x (Name.forcesMem_mono (hr.trans ht) hx)⟩

theorem forcesIn_congr (D : Name Q) (φ : setLanguage.BoundedFormula α n) (a a' : α → Name Q) (b b' : Fin n → Name Q)
    (p : Q) (ha : ∀ i, (a i).ForcesEq (a' i) p) (hb : ∀ i, (b i).ForcesEq (b' i) p) :
    ForcesIn D φ a b p ↔ ForcesIn D φ a' b' p := by
  have term (v : setLanguage.Term (α ⊕ Fin n)) : (Sum.elim a b (varOf v)).ForcesEq (Sum.elim a' b' (varOf v)) p := by
    rcases varOf v with i|i; exact ha i; exact hb i
  induction φ generalizing p with
  | falsum => rfl
  | equal s t => exact ⟨fun h => Name.forcesEq_trans (Name.forcesEq_symm (term s)) (Name.forcesEq_trans h (term t)),
      fun h => Name.forcesEq_trans (term s) (Name.forcesEq_trans h (Name.forcesEq_symm (term t)))⟩
  | rel R xs => cases R; exact ⟨Name.forcesMem_congr (term (xs 0)) (term (xs 1)),Name.forcesMem_congr (Name.forcesEq_symm (term (xs 0))) (Name.forcesEq_symm (term (xs 1)))⟩
  | imp φ ψ ih jh =>
    apply forall_congr'; intro q; apply forall_congr'; intro hq
    exact imp_congr (ih b b' q (fun i => Name.forcesEq_mono hq (ha i)) (fun i => Name.forcesEq_mono hq (hb i))
      (fun z => Name.forcesEq_mono hq (term z))) (jh b b' q (fun i => Name.forcesEq_mono hq (ha i))
      (fun i => Name.forcesEq_mono hq (hb i)) (fun z => Name.forcesEq_mono hq (term z)))
  | all φ ih =>
    apply forall_congr'; intro q; apply forall_congr'; intro hq; apply forall_congr'; intro x; apply forall_congr'; intro _
    have eb (i) : Name.ForcesEq (Fin.snoc (α := fun _ => Name Q) b x i) (Fin.snoc (α := fun _ => Name Q) b' x i) q := Fin.lastCases
      (by simpa using Name.forcesEq_refl x q) (fun k => by simpa using Name.forcesEq_mono hq (hb k)) i
    apply ih _ _ q (fun i => Name.forcesEq_mono hq (ha i)) eb
    intro t; rcases varOf t with i|i; exact Name.forcesEq_mono hq (ha i); exact eb i

end
end Forcing.SetFormula
