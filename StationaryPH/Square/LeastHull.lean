import StationaryPH.Square.DefinableHull

namespace Square.Jensen.Hull
open Set FirstOrder Forcing Forcing.SetFormula
open Constructible (ordinal mem_ordinal ordinal_rank_eq rank_ordinal)
universe u
noncomputable section

private def termF {ι : Type} {n : ℕ} (s : Expression (Fin n)) (y : ι) (p : Fin n → ι) : Fml ι :=
  Language.Formula.iExs (Fin n) (Language.BoundedFormula.iInf (fun i : Fin n =>
    ordinalF (Sum.inl (p i)) ⊓ levelF.{u} (Sum.inl (p i)) (Sum.inr i)) ⊓
    Expression.formula.{u} s (Sum.inl y) Sum.inr)

private theorem realize_termF {β : Ordinal.{u}} {ι : Type} {n : ℕ} (ρ : ι → (level β).toSet)
    (s : Expression (Fin n)) (y : ι) (p : Fin n → ι) : (termF.{u} s y p).Realize ρ ↔
    ∃ v : Fin n → Iio β, (∀ i, (ρ (p i)).1 = ordinal (v i).1) ∧
      (ρ y).1 = s.eval (fun i => level (v i).1) := by
  have tr : Transitive (level β).toSet := transitive_level β
  have infR {σ : Type} (a : Fin n → Fml σ) (r : σ → (level β).toSet) :
      Language.Formula.Realize (Language.BoundedFormula.iInf a) r ↔ ∀ i, (a i).Realize r :=
    Language.BoundedFormula.realize_iInf
  simp only [termF,Language.Formula.realize_iExs,Language.Formula.realize_inf,infR,realize_ordinalF tr,
    Expression.realize_formula tr,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨Y,hY,h⟩
    have ord (i) : (ρ (p i)).1 = ordinal (ρ (p i)).1.rank := (ordinal_rank_eq (hY i).1).symm
    have lv (i) : (Y i).1 = level (ρ (p i)).1.rank := eq_level_of_realize tr (level_closed _) (Sum.elim ρ Y) (i := Sum.inl (p i)) (y := Sum.inr i) (ord i) (hY i).2
    exact ⟨fun i => ⟨_,level_mem_level_iff.1 ((lv i) ▸ (Y i).2)⟩,ord,h.trans (congrArg (fun a => s.eval a) (funext lv))⟩
  · rintro ⟨v,hv,h⟩
    let Y (i) : (level β).toSet := ⟨level (v i).1,level_mem_level (v i).2⟩
    exact ⟨Y,fun i => ⟨hv i ▸ Constructible.ordinal_isOrdinal _,realize_levelF_of_graph tr (level_closed _) (Sum.elim ρ Y) (i := Sum.inl (p i)) (y := Sum.inr i) (hv i)
      (level_mono (Order.succ_le_iff.2 (v i).2) (levelGraph_mem _)) rfl⟩,h⟩

private def candidate {ι : Type} {n : ℕ} (φ : Fml (ι ⊕ Unit)) (s : Expression (Fin n)) : Fml (ι ⊕ Fin n) :=
  exSets fun l y => φ.relabel (Sum.elim (l ∘ Sum.inl) (fun _ => y)) ⊓ termF.{u} s y (l ∘ Sum.inr)

private theorem realize_candidate {β : Ordinal.{u}} {ι : Type} {n : ℕ} (φ : Fml (ι ⊕ Unit)) (s : Expression (Fin n))
    (p : ι → (level β).toSet) (t : Fin n → (level β).toSet) : (candidate.{u} φ s).Realize (Sum.elim p t) ↔
    ∃ x : (level β).toSet, φ.Realize (extend p x) ∧ ∃ v : Fin n → Iio β,
      (∀ i, (t i).1 = ordinal (v i).1) ∧ x.1 = s.eval (fun i => level (v i).1) := by
  simp only [candidate,realize_exSets,Language.Formula.realize_inf,Language.Formula.realize_relabel,realize_termF]
  have e (x : (level β).toSet) : extend (Sum.elim p t) x ∘ Sum.elim (Sum.inl ∘ Sum.inl) (fun _ : Unit => Sum.inr ()) =
      extend p x := by funext i; cases i <;> rfl
  simp only [e,extend,Function.comp_apply,Sum.elim_inl,Sum.elim_inr]

/-- Every first-order existential statement over a J-level has a witness in
a definably closed set containing the parameters. -/
theorem exists_mem {β : Ordinal.{u}} {S : Set (level β).toSet} (hs : DefinablyClosed S)
    {ι : Type} (φ : Fml (ι ⊕ Unit)) (p : ι → (level β).toSet) (hp : ∀ i, p i ∈ S)
    (ex : ∃ x : (level β).toSet, φ.Realize (extend p x)) : ∃ x ∈ S, φ.Realize (extend p x) := by
  obtain ⟨x,hx⟩ := ex
  obtain ⟨n,v,s,ev⟩ := Expression.finite_level_presentation β x
  let ψ := candidate.{u} φ s
  have tr : Transitive (level β).toSet := transitive_level β
  have ok (t : Fin n → (level β).toSet) (h : ψ.Realize (Sum.elim p t)) (i) : (t i).1.IsOrdinal := by
    obtain ⟨_,_,u,hu,_⟩ := (realize_candidate φ s p t).1 h
    exact hu i ▸ Constructible.ordinal_isOrdinal _
  obtain ⟨t,ht,hw⟩ := exists_ordinals_mem tr hs n ψ p hp ok
    ⟨fun i => mark (v i).2,(realize_candidate φ s p _).2 ⟨x,hx,v,fun _ => rfl,ev.symm⟩⟩
  obtain ⟨y,hy,w,hw,ey⟩ := (realize_candidate φ s p t).1 hw
  let χ := termF.{u} s (Sum.inr () : Fin n ⊕ Unit) Sum.inl
  refine ⟨y,hs χ t ht y ((realize_termF _ s _ _).2 ⟨w,hw,ey⟩) ?_,hy⟩
  intro z hz
  obtain ⟨w',hw',ez⟩ := (realize_termF _ s _ _).1 hz
  have e (i) : (w' i).1 = (w i).1 := by
    simpa only [rank_ordinal] using congrArg ZFSet.rank ((hw' i).symm.trans (hw i))
  exact Subtype.ext (ez.trans ((congrArg (fun a => s.eval a) (funext (fun i => congrArg level (e i)))).trans ey.symm))

end
end Square.Jensen.Hull
