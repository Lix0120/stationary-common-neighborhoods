import StationaryPH.Forcing.ForcingTheorem

namespace Forcing.SetFormula
open Set FirstOrder FirstOrder.Language
open Fin
universe u
noncomputable section
variable {P : Type u} [Preorder P] {T : Set (Name P)} {α β : Type}

/-- Substitution of names forced equal at p in any membership formula. -/
theorem forces_congr {n} (φ : setLanguage.BoundedFormula α n) (a b : α → T) (s t : Fin n → T) (p : P)
    (ha : ∀ i, Name.ForcesEq (a i).1 (b i).1 p) (hs : ∀ i, Name.ForcesEq (s i).1 (t i).1 p) :
    Forces T φ a s p ↔ Forces T φ b t p := by
  have term (v : setLanguage.Term (α ⊕ Fin n)) : Name.ForcesEq (nameOf a s v) (nameOf b t v) p := by
    unfold nameOf
    rcases varOf v with i | i; exact ha i; exact hs i
  induction φ generalizing p with
  | falsum => rfl
  | equal x y => exact ⟨fun h => Name.forcesEq_trans (Name.forcesEq_symm (term x)) (Name.forcesEq_trans h (term y)),
      fun h => Name.forcesEq_trans (term x) (Name.forcesEq_trans h (Name.forcesEq_symm (term y)))⟩
  | rel R x => cases R; exact ⟨Name.forcesMem_congr (term (x 0)) (term (x 1)),
      Name.forcesMem_congr (Name.forcesEq_symm (term (x 0))) (Name.forcesEq_symm (term (x 1)))⟩
  | imp φ ψ ih jh =>
    apply forall_congr'; intro q; apply forall_congr'; intro hq
    exact imp_congr (ih s t q (fun i => Name.forcesEq_mono hq (ha i)) (fun i => Name.forcesEq_mono hq (hs i))
      (fun v => Name.forcesEq_mono hq (term v))) (jh s t q (fun i => Name.forcesEq_mono hq (ha i))
        (fun i => Name.forcesEq_mono hq (hs i)) (fun v => Name.forcesEq_mono hq (term v)))
  | @all n φ ih =>
    apply forall_congr'; intro x
    have hb (i : Fin (n+1)) : Name.ForcesEq ((Fin.snoc s x : Fin (n+1) → T) i).1 ((Fin.snoc t x : Fin (n+1) → T) i).1 p :=
      Fin.lastCases (by simp [Name.forcesEq_refl]) (fun j => by simpa only [Fin.snoc_castSucc] using hs j) i
    apply ih _ _ p ha hb
    intro v; unfold nameOf; rcases varOf v with i|i; exact ha i; exact hb i

private theorem varOf_relabel {γ δ : Type} (g : γ → δ) (v : setLanguage.Term γ) :
    varOf (v.relabel g) = g (varOf v) := by cases v with | var _ => rfl | func f _ => exact f.elim

theorem forces_relabel {k n} (φ : setLanguage.BoundedFormula α n) (g : α → β ⊕ Fin k) (a : β → T)
    (b : Fin (k+n) → T) (p : P) : Forces T (φ.relabel g) a b p ↔
      Forces T φ (Sum.elim a (b ∘ Fin.castAdd n) ∘ g) (b ∘ Fin.natAdd k) p := by
  have term {n} (x : setLanguage.Term (α ⊕ Fin n)) (b : Fin (k+n) → T) :
      nameOf a b (x.relabel (BoundedFormula.relabelAux g n)) =
        nameOf (Sum.elim a (b ∘ Fin.castAdd n) ∘ g) (b ∘ Fin.natAdd k) x := by
    unfold nameOf; rw [varOf_relabel]
    exact congrArg Subtype.val (congrFun (BoundedFormula.sum_elim_comp_relabelAux (g := g) (v := a) (xs := b)) (varOf x))
  induction φ generalizing p with
  | falsum => rfl
  | equal s t => exact (congrArg₂ (fun x y => Name.ForcesEq x y p) (term s b) (term t b)).to_iff
  | rel R ts => cases R; exact (congrArg₂ (fun x y => Name.ForcesMem x y p) (term (ts 0) b) (term (ts 1) b)).to_iff
  | imp φ ψ ih jh =>
    apply forall_congr'; intro q; apply forall_congr'; intro _
    exact imp_congr (ih b q) (jh b q)
  | @all n φ ih =>
    simp only [BoundedFormula.relabel,BoundedFormula.mapTermRel,BoundedFormula.castLE_rfl,Forces]
    apply forall_congr'; intro y
    exact (ih (Fin.snoc b y) p).trans (by simp)

abbrev Holds (T : Set (Name P)) (φ : Fml α) (a : α → T) (p : P) := Forces T φ a Fin.elim0 p

theorem holds_relabel (φ : Fml α) (g : α → β) (a : β → T) (p : P) :
    Holds T (φ.relabel g) a p ↔ Holds T φ (a ∘ g) p := by
  have h := forces_relabel φ (Sum.inl ∘ g : α → β ⊕ Fin 0) a Fin.elim0 p
  apply h.trans
  change Forces T φ (a ∘ g) _ p ↔ Forces T φ (a ∘ g) _ p
  rw [Subsingleton.elim (Fin.elim0 ∘ Fin.natAdd 0 : Fin 0 → T) Fin.elim0]

private theorem forces_alls {n} (φ : setLanguage.BoundedFormula α n) (a : α → T) (p : P) :
    Holds T φ.alls a p ↔ ∀ b : Fin n → T, Forces T φ a b p := by
  induction n with
  | zero => exact ⟨fun h b => Subsingleton.elim (Fin.elim0 : Fin 0 → T) b ▸ h,fun h => h _⟩
  | succ n ih =>
    rw [BoundedFormula.alls,ih]
    exact ⟨fun h xs => Fin.snoc_init_self xs ▸ h _ _,fun h xs x => h (Fin.snoc xs x)⟩

abbrev addArg (ρ : α → T) (z : T) : α ⊕ Unit → T := Sum.elim ρ (fun _ => z)

theorem holds_allSets (B : Body α) (a : α → T) (p : P) : Holds T (allSets B) a p ↔
    ∀ x : T, Holds T (B Sum.inl (.inr ())) (addArg a x) p := by
  let e := Classical.choice (Classical.choose_spec (Finite.exists_equiv_fin Unit))
  rw [allSets,Formula.iAlls,forces_alls]
  simp only [forces_relabel]
  have h (f : Fin _ → T) : (Sum.elim a (f ∘ Fin.castAdd 0) ∘ Sum.map id e) = addArg a (f (e ())) := by
    funext t; rcases t with i|⟨⟩ <;> rfl
  let n := Classical.choose (Finite.exists_equiv_fin Unit)
  have Hf (f : Fin n → T) : Forces T (B Sum.inl (.inr ())) (Sum.elim a (f ∘ Fin.castAdd 0) ∘
      (fun i => Sum.map id e i)) (f ∘ Fin.natAdd n) p ↔ Holds T (B Sum.inl (.inr ())) (addArg a (f (e ()))) p := by
    rw [show (Sum.elim a (f ∘ Fin.castAdd 0) ∘ (fun i => Sum.map id e i)) = _ from h f,
      Subsingleton.elim (f ∘ Fin.natAdd n : Fin 0 → T) Fin.elim0]
  exact ⟨fun H x => (Hf (fun _ => x)).1 (H _),fun H f => (Hf f).2 (H _)⟩

theorem holds_not (φ : Fml α) (a : α → T) (p : P) :
    Holds T φ.not a p ↔ ∀ q ≤ p, ¬ Holds T φ a q := Iff.rfl

theorem holds_inf (φ ψ : Fml α) (a : α → T) (p : P) :
    Holds T (φ ⊓ ψ) a p ↔ Holds T φ a p ∧ Holds T ψ a p := by
  constructor
  · intro H
    have dense (q : P) (hq : q ≤ p) : ∃ r ≤ q, Holds T φ a r ∧ Holds T ψ a r := by
      by_contra! hn
      exact H q hq (fun r hr hφ s hs hψ => hn s (hs.trans hr) (forces_mono _ φ a Fin.elim0 hs hφ) hψ)
    exact ⟨forces_of_dense _ φ _ _ _ (fun q hq => (dense q hq).imp (fun _ h => ⟨h.1,h.2.1⟩)),
      forces_of_dense _ ψ _ _ _ (fun q hq => (dense q hq).imp (fun _ h => ⟨h.1,h.2.2⟩))⟩
  · rintro ⟨hφ,hψ⟩ q hq h
    exact h q le_rfl (forces_mono _ φ a Fin.elim0 hq hφ) q le_rfl (forces_mono _ ψ a Fin.elim0 hq hψ)

theorem holds_exSets (B : Body α) (a : α → T) (p : P) : Holds T (exSets B) a p ↔
    ∀ q ≤ p, ∃ r ≤ q, ∃ x : T, Holds T (B Sum.inl (.inr ())) (addArg a x) r := by
  simp only [exSets,holds_not,holds_allSets,not_forall,exists_prop,not_not]
  exact forall_congr' fun _ => forall_congr' fun _ => ⟨fun ⟨x,r,h,t⟩ => ⟨r,h,x,t⟩,fun ⟨r,h,x,t⟩ => ⟨x,r,h,t⟩⟩

theorem holds_exIn (b : α) (B : Body α) (a : α → T) (p : P) : Holds T (exIn b B) a p ↔
    ∀ q ≤ p, ∃ r ≤ q, ∃ x : T, Name.ForcesMem x.1 (a b).1 r ∧ Holds T (B Sum.inl (.inr ())) (addArg a x) r := by
  change Holds T ((allSets _).not) a p ↔ _
  rw [holds_not]
  constructor
  · intro H q hq
    by_contra! hn
    apply H q hq
    apply (holds_allSets _ a q).2
    intro x s hs hmem t ht hB
    exact hn t (ht.trans hs) x (Name.forcesMem_mono ht hmem) hB
  · intro H q hq hn
    obtain ⟨r,hr,x,hm,ht⟩ := H q hq
    exact (holds_allSets _ a q).1 hn x r hr hm r le_rfl ht

end
end Forcing.SetFormula
