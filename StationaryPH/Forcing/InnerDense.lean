import StationaryPH.Iteration.InternalGeneric
import StationaryPH.Forcing.InnerModel

namespace Forcing.ForcedEmbedding
open Set Cardinal FirstOrder SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {W : Set ZFSet.{u}} {κ : Cardinal.{u}} {Q : Type u} [Preorder Q] [OrderTop Q]
variable {α : Type} [Finite α] {j : ForcedEmbedding W κ Q ⊤} {D : j.T} {H : Name Q}

private def sepF (φ : Fml (Unit ⊕ α)) : Fml (Unit ⊕ α) :=
  exSets fun i b => allSets fun k x => (isMem x (k b)).iff
    (isMem x (k (i (.inl ()))) ⊓ φ.relabel (Sum.elim (fun _ => x) (k ∘ i ∘ Sum.inr)))

theorem separate_formula (j : ForcedEmbedding W κ Q ⊤) (D : j.T) (φ : Fml (Unit ⊕ α)) (ρ : α → j.T) (p : Q) :
    ∃ t ≤ p, ∃ U : j.T, ∀ x : j.T, ∀ r ≤ t, x.1.ForcesMem U.1 r ↔
      x.1.ForcesMem D.1 r ∧ Holds j.T φ (Sum.elim (fun _ => x) ρ) r := by
  let a := Sum.elim (fun _ : Unit => D) ρ
  have real (v : Unit ⊕ α → W) : (sepF φ).Realize v := by
    obtain ⟨z,hz⟩ := j.source.separate φ (v ∘ Sum.inr) (v (.inl ()))
    rw [sepF,realize_exSets]; refine ⟨z,?_⟩
    rw [realize_allSets]; intro x
    simp only [Language.Formula.realize_iff,Language.Formula.realize_inf,Language.Formula.realize_relabel,realize_isMem,
      extend,Sum.elim_inl,Sum.elim_inr]
    exact (hz x).trans (and_congr_right' (by
      apply Iff.of_eq
      apply congrArg (fun z => φ.Realize z)
      funext i; rcases i with _|i <;> rfl))
  have h := j.universal_finite (sepF φ) real a
  unfold sepF at h
  obtain ⟨t,ht,U,hU⟩ := (holds_exSets _ _ _).1 h p le_top
  refine ⟨t,ht,U,fun x r hr => ?_⟩
  let b := addArg (addArg a U) x
  let f : Unit ⊕ α → ((Unit ⊕ α) ⊕ Unit) ⊕ Unit := Sum.elim (fun _ => .inr ()) (Sum.inl ∘ Sum.inl ∘ Sum.inr)
  have eq : b ∘ f = Sum.elim (fun _ => x) ρ := by funext i; rcases i with _|i <;> rfl
  exact (holds_iff_at ((holds_allSets _ _ _).1 hU x) hr).trans ((holds_inf _ _ _ _).trans
    (and_congr_right' ((holds_relabel φ f b r).trans (eq ▸ Iff.rfl))))

theorem GenericName.meets_definable_dense (g : GenericName j D H) (φ : Fml (Unit ⊕ α)) (ρ : α → j.T) (q : Q)
    (dense : ∀ x : j.T, ∀ r ≤ q, x.1.ForcesMem D.1 r → ∃ t ≤ r, ∃ y : j.T,
      y.1.ForcesMem D.1 t ∧ x.1.ForcesSubset y.1 t ∧ Holds j.T φ (Sum.elim (fun _ => y) ρ) t)
    (p : Q) (hp : p ≤ q) : ∃ t ≤ p, ∃ y : j.T, y.1.ForcesMem H t ∧ Holds j.T φ (Sum.elim (fun _ => y) ρ) t := by
  obtain ⟨s,hs,U,hU⟩ := j.separate_formula D φ ρ p
  have hd : Holds j.T (denseSubset (0 : Fin 2) 1) ![D,U] s := by
    apply (j.holds_denseSubset _ 0 1 s).2
    intro x r hr hx
    obtain ⟨y,ey⟩ := j.local_member le_top (Name.forcesMem_mono le_top D.2) hx
    obtain ⟨t,ht,b,bd,hb,hφ⟩ := dense y r (hr.trans (hs.trans hp))
      (Name.forcesMem_congr (Name.forcesEq_symm ey) (Name.forcesEq_refl _ _) hx)
    exact ⟨t,ht,b.1,bd,(hU b t (ht.trans hr)).2 ⟨bd,hφ⟩,
      Name.forcesSubset_trans (Name.forcesSubset_of_eq (Name.forcesEq_symm (Name.forcesEq_mono ht ey))) hb⟩
  obtain ⟨t,ht,x,hx,hxu⟩ := g.meets U s hd s le_rfl
  obtain ⟨y,ey⟩ := j.local_member le_top (Name.forcesMem_mono le_top U.2) hxu
  have convert := fun (z : Name Q) => Name.forcesMem_congr (Name.forcesEq_symm ey) (Name.forcesEq_refl z t)
  exact ⟨t,ht.trans hs,y,convert H hx,((hU y t ht).1 (convert U.1 hxu)).2⟩

end
end Forcing.ForcedEmbedding
