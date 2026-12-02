import StationaryPH.Iteration.FilterNameTruth

namespace Forcing.GenericFilterName
open Set FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {P S : Type u} [Preorder P] [OrderTop P] [Preorder S] [OrderTop S] {M : Set ZFSet.{u}} {w : P → ZFSet.{u}}
variable (g : GenericFilterName M w S)

omit [OrderTop S] in
theorem dense_top (m : PosetIn M w) (s : S) : ∃ t ≤ s, g.mem t ⊤ := by
  obtain ⟨t,ht,p,_,hm⟩ := g.meets univ (range_eq_subsetCode w ▸ m.carrier) (fun p => ⟨p,le_rfl,trivial⟩) s
  exact ⟨t,ht,g.up le_top hm⟩

theorem eval_check (m : PosetIn M w) (x : ZFSet.{u}) (s : S) : (g.eval (check x)).ForcesEq (check x) s := by
  induction x using ZFSet.inductionOn generalizing s with | h x ih =>
    rw [check_eq (P := P),check_eq (P := S)]
    constructor
    · intro i t _ _
      exact ⟨t,le_rfl,i.1,le_top,ih _ ((equivShrink x.toSet).symm i.1).2 t⟩
    · intro j t _ _
      obtain ⟨u,hu,hm⟩ := g.dense_top m t
      exact ⟨u,hu,⟨j,u,hm⟩,le_rfl,ih _ ((equivShrink x.toSet).symm j).2 u⟩

variable [Small.{u} M]
private abbrev Code (M : Set ZFSet.{u}) [Small.{u} M] (w : P → ZFSet.{u}) :=
  {i : Shrink.{u} M // ∃ τ : internalNames M w, τ.1.code w = ((equivShrink M).symm i).1}

/-- The S-name for the extension of the material set model M by the named P-filter. -/
def model : Name S := .mk (Code M w) (fun i => g.eval i.2.choose.1) (fun _ => ⊤)

theorem mem_model (W : ZFCMinus M) (m : PosetIn M w) (hw : Function.Injective w) (τ : internalNames M w) (s : S) :
    (g.eval τ.1).ForcesMem g.model s := by
  let z : M := ⟨τ.1.code w,τ.2⟩
  let i : Code M w := ⟨equivShrink M z,τ,by simp [z]⟩
  have eqn : i.2.choose.1.code w = τ.1.code w := by
    simpa only [i,Equiv.symm_apply_apply,z] using i.2.choose_spec
  intro t _
  obtain ⟨u,hu,hm⟩ := g.dense_top m t
  refine ⟨u,hu,i,le_top,(g.eq_iff (m.atomicDefinability W hw) W.transitive τ.2 i.2.choose.2 u).2 ?_⟩
  exact g.locally_of hm (Name.forcesEq_of_code_eq hw _ _ eqn.symm ⊤)

omit [OrderTop P] [OrderTop S] [Small.{u} M] in
private theorem eval_child (W : ZFCMinus M) (τ : internalNames M w) (j : (g.eval τ.1).index) :
    ∃ σ : internalNames M w, (g.eval τ.1).child j = g.eval σ.1 := by
  obtain ⟨⟨I,c,d⟩,hm⟩ := τ
  exact ⟨⟨c j.1,hereditaryNames_of_transitive M w W.transitive _ _ _ hm j.1⟩,rfl⟩

theorem model_transitive (W : ZFCMinus M) (m : PosetIn M w) (hw : Function.Injective w)
    (a b : Name S) (s : S) (ha : a.ForcesMem g.model s) (hb : b.ForcesMem a s) : b.ForcesMem g.model s := by
  apply Name.forcesMem_of_dense; intro t ht
  obtain ⟨u,hu,i,_,he⟩ := ha t ht
  let τ : internalNames M w := i.2.choose
  have H := Name.forcesMem_congr (Name.forcesEq_refl _ _) he (Name.forcesMem_mono (hu.trans ht) hb)
  obtain ⟨z,hz,j,_,eq⟩ := Name.forcesMem_iff.1 H u le_rfl
  obtain ⟨σ,hs⟩ := g.eval_child W τ j
  exact ⟨z,hz.trans hu,Name.forcesMem_congr (Name.forcesEq_symm (hs ▸ eq)) (Name.forcesEq_refl _ _) (g.mem_model W m hw σ z)⟩

theorem holds_model (W : ZFCMinus M) (m : PosetIn M w) (hw : Function.Injective w) {n : ℕ}
    (φ : Fml (Fin n)) (a : Fin n → internalNames M w) (s : S) :
    g.locally (Holds (internalNames M w) φ a) s ↔ Holds (modelNames g.model s) φ
      (fun i => ⟨g.eval (a i).1,g.mem_model W m hw (a i) s⟩) s := by
  let inj (x : g.names) : modelNames g.model s := ⟨x.1,by obtain ⟨z,he⟩ := x.2; exact he ▸ g.mem_model W m hw z s⟩
  have cover (x : modelNames g.model s) (t : S) (ht : t ≤ s) : ∃ u ≤ t, ∃ c : g.names, (inj c).1.ForcesEq x.1 u := by
    obtain ⟨u,hu,j,_,he⟩ := x.2 t ht
    exact ⟨u,hu,g.name j.2.choose,Name.forcesEq_symm he⟩
  have z := g.forces_iff W m hw φ a Fin.elim0 s
  have y := forces_of_local_representatives inj (fun _ => rfl) s cover φ (g.name ∘ a) (g.name ∘ (Fin.elim0 : Fin 0 → internalNames M w)) s le_rfl
  have nil : inj ∘ g.name ∘ (Fin.elim0 : Fin 0 → internalNames M w) = Fin.elim0 := funext (fun j => j.elim0)
  rw [← Function.comp_assoc,nil] at y
  exact z.symm.trans y

end
end Forcing.GenericFilterName
