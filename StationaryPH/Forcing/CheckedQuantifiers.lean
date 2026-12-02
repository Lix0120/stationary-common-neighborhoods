import StationaryPH.Forcing.CheckedBounded

namespace Forcing.SetFormula
open Set FirstOrder
universe u
noncomputable section
variable {P : Type u} [Preorder P] [OrderTop P] {T : Set (Name P)} {α : Type}

omit [OrderTop P] in
theorem holds_sup_dense (φ ψ : Fml α) (ρ : α → T) (p : P) : Holds T (φ ⊔ ψ) ρ p ↔
    ∀ q ≤ p, ∃ r ≤ q, Holds T φ ρ r ∨ Holds T ψ ρ r := by
  constructor
  · intro H q hq
    by_cases h : ∃ r ≤ q, Holds T φ ρ r
    · obtain ⟨r,hr,h⟩ := h; exact ⟨r,hr,Or.inl h⟩
    · exact ⟨q,le_rfl,Or.inr (H q hq (fun r hr hφ => h ⟨r,hr,hφ⟩))⟩
  · intro H q hq hn
    apply forces_of_dense
    intro r hr
    obtain ⟨s,hs,h | h⟩ := H r (hr.trans hq)
    · exact (hn s (hs.trans hr) h).elim
    · exact ⟨s,hs,h⟩

omit [OrderTop P] in
theorem holds_body_congr (B : Body α) (a : α → T) {z w : T} {q : P} (h : z.1.ForcesEq w.1 q) :
    Holds T (B Sum.inl (.inr ())) (addArg a z) q ↔ Holds T (B Sum.inl (.inr ())) (addArg a w) q := by
  apply forces_congr
  · intro i; rcases i with i|⟨⟩
    · exact Name.forcesEq_refl _ _
    · exact h
  · intro i; exact i.elim0

theorem holds_allIn_ground (b : α) (B : Body α) (a : α → T) (q : P) (S : ZFSet.{u})
    (eqb : (a b).1.ForcesEq (check S) q) (Y : S.toSet → T)
    (ey : ∀ x, (Y x).1.ForcesEq (check x.1) q) :
    Holds T (allIn b B) a q ↔ ∀ i, Holds T (B Sum.inl (.inr ())) (addArg a (Y i)) q := by
  unfold allIn
  rw [holds_allSets]
  constructor
  · intro H i
    exact H (Y i) q le_rfl (Name.forcesMem_congr (Name.forcesEq_symm (ey i)) (Name.forcesEq_symm eqb)
      ((Name.forcesMem_check_iff _ _ _).2 i.2))
  · intro H y r hr hm
    have h := Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_mono hr eqb) hm
    apply forces_of_dense
    intro t ht
    obtain ⟨s,hs,x,hx,he⟩ := Name.dense_check_eq h t ht
    let i : S.toSet := ⟨x,hx⟩
    have hsq := hs.trans (ht.trans hr)
    have eyi := Name.forcesEq_trans (Name.forcesEq_mono hsq (ey i)) (Name.forcesEq_symm he)
    exact ⟨s,hs,(holds_body_congr B a eyi).1 (forces_mono _ _ _ _ hsq (H i))⟩

theorem holds_exIn_ground (b : α) (B : Body α) (a : α → T) (q : P) (S : ZFSet.{u})
    (eqb : (a b).1.ForcesEq (check S) q) (Y : S.toSet → T)
    (ey : ∀ x, (Y x).1.ForcesEq (check x.1) q) :
    Holds T (exIn b B) a q ↔ ∀ t ≤ q, ∃ s ≤ t, ∃ i,
      Holds T (B Sum.inl (.inr ())) (addArg a (Y i)) s := by
  rw [holds_exIn]
  constructor
  · intro H t ht
    obtain ⟨r,hr,y,hy,h⟩ := H t ht
    have hx := Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_mono (hr.trans ht) eqb) hy
    obtain ⟨s,hs,x,hm,he⟩ := Name.dense_check_eq hx r le_rfl
    let i : S.toSet := ⟨x,hm⟩
    have eyi := Name.forcesEq_trans he (Name.forcesEq_symm (Name.forcesEq_mono (hs.trans (hr.trans ht)) (ey i)))
    exact ⟨s,hs.trans hr,i,(holds_body_congr B a eyi).1 (forces_mono _ _ _ _ hs h)⟩
  · intro H t ht
    obtain ⟨s,hs,i,h⟩ := H t ht
    exact ⟨s,hs,Y i,Name.forcesMem_congr (Name.forcesEq_symm (Name.forcesEq_mono (hs.trans ht) (ey i)))
      (Name.forcesEq_symm (Name.forcesEq_mono (hs.trans ht) eqb)) ((Name.forcesMem_check_iff _ _ _).2 i.2),h⟩

end
end Forcing.SetFormula

namespace Forcing.ForcedEmbedding
open Set FirstOrder Cardinal SetFormula Fin
universe u
variable {Q : Type u} [Preorder Q] [OrderTop Q] {p : Q} {W : Set ZFSet.{u}} {κ : Cardinal.{u}}

open private Forcing.SetFormula.forces_alls from StationaryPH.Forcing.FormulaCalculus

theorem universal (j : ForcedEmbedding W κ Q p) {n : ℕ} (φ : Fml (Fin n))
    (h : ∀ v : Fin n → W, φ.Realize v) (v : Fin n → j.T) : Holds j.T φ v p := by
  let F := Language.BoundedFormula.relabel (Sum.inr : Fin n → Fin 0 ⊕ Fin n) φ
  have hf : F.alls.Realize (Fin.elim0 : Fin 0 → W) := by
    rw [Language.BoundedFormula.realize_alls]
    intro t
    simpa only [F,Language.BoundedFormula.realize_relabel,Sum.elim_comp_inr,Fin.castAdd_zero,cast_refl,
      Function.comp_id,Subsingleton.elim (t ∘ Fin.natAdd n : Fin 0 → W) default] using h t
  have H := (Forcing.SetFormula.forces_alls F _ p).1 (j.elementary F.alls Fin.elim0 hf) v
  have Hv := (forces_relabel φ (Sum.inr : Fin n → Fin 0 ⊕ Fin n) _ v p).1 H
  simpa only [Sum.elim_comp_inr,Fin.castAdd_zero,cast_refl,Function.comp_id,
    Subsingleton.elim (v ∘ Fin.natAdd n : Fin 0 → j.T) Fin.elim0] using Hv

theorem universal_finite (j : ForcedEmbedding W κ Q p) {α : Type} [Finite α] (φ : Fml α)
    (h : ∀ v : α → W, φ.Realize v) (v : α → j.T) : Holds j.T φ v p := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin α
  have H := j.universal (φ.relabel e) (fun ρ => Language.Formula.realize_relabel.2 (h (ρ ∘ e))) (v ∘ e.symm)
  simpa only [holds_relabel,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using H

theorem formula_iff (j : ForcedEmbedding W κ Q p) {α : Type} [Finite α] (φ ψ : Fml α)
    (h : ∀ v : α → W, φ.Realize v ↔ ψ.Realize v) (v : α → j.T) {q : Q} (hq : q ≤ p) :
    Holds j.T φ v q ↔ Holds j.T ψ v q :=
  holds_iff_at (j.universal_finite (φ.iff ψ) (fun a => Language.Formula.realize_iff.2 (h a)) v) hq

end Forcing.ForcedEmbedding
