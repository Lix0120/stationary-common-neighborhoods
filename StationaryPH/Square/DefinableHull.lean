import StationaryPH.Square.OrdinalParameters
import StationaryPH.Square.WitnessStage

namespace Square.Jensen.Hull
open Set FirstOrder Forcing Forcing.SetFormula
open Constructible (ordinal mem_ordinal ordinal_rank_eq rank_ordinal)
universe u
noncomputable section
variable {W : Set ZFSet.{u}}

/-- Closure under unique first-order definitions with parameters in S. -/
def DefinablyClosed (S : Set W) : Prop :=
  ∀ {ι : Type} (φ : Fml (ι ⊕ Unit)) (p : ι → W), (∀ i, p i ∈ S) →
    ∀ x : W, φ.Realize (extend p x) → (∀ y : W, φ.Realize (extend p y) → y = x) → x ∈ S

theorem exists_ordinal_mem {S : Set W} (tr : Transitive W) (hs : DefinablyClosed S)
    {ι : Type} (φ : Fml (ι ⊕ Unit)) (p : ι → W) (hp : ∀ i, p i ∈ S)
    (ex : ∃ x : W, x.1.IsOrdinal ∧ φ.Realize (extend p x)) :
    ∃ x ∈ S, x.1.IsOrdinal ∧ φ.Realize (extend p x) := by
  let A : Set Ordinal.{u} := {α | ∃ x : W, x.1 = ordinal α ∧ φ.Realize (extend p x)}
  obtain ⟨a,ha,hφ⟩ := ex
  have ne : A.Nonempty := ⟨a.1.rank,a,(ordinal_rank_eq ha).symm,hφ⟩
  let μ := wellFounded_lt.min A ne
  obtain ⟨x,hx,ok⟩ := wellFounded_lt.min_mem A ne
  let χ : Fml (ι ⊕ Unit) := ordinalF (Sum.inr ()) ⊓ (φ ⊓ allSets fun l y =>
    (isMem y (l (Sum.inr ()))).imp ((φ.relabel (Sum.elim (l ∘ Sum.inl) (fun _ => y))).not))
  have hc (v : W) : χ.Realize (extend p v) ↔ v.1.IsOrdinal ∧ φ.Realize (extend p v) ∧
      ∀ z : W, z.1 ∈ v.1 → ¬ φ.Realize (extend p z) := by
    simp only [χ,Language.Formula.realize_inf,realize_ordinalF tr,realize_allSets,Language.Formula.realize_imp,
      Language.Formula.realize_not,Language.Formula.realize_relabel,realize_isMem]
    have e (z : W) : extend (extend p v) z ∘ Sum.elim (Sum.inl ∘ Sum.inl) (fun _ : Unit => Sum.inr ()) = extend p z := by
      funext i; cases i <;> rfl
    simp only [e,extend,Sum.elim_inr,Sum.elim_inl]
  have min (v : W) (o : v.1.IsOrdinal) (h : φ.Realize (extend p v)) : μ ≤ v.1.rank :=
    le_of_not_gt (wellFounded_lt.not_lt_min A ne (show v.1.rank ∈ A from ⟨v,(ordinal_rank_eq o).symm,h⟩))
  have xo : x.1.IsOrdinal := hx ▸ Constructible.ordinal_isOrdinal _
  have rx : x.1.rank = μ := hx ▸ rank_ordinal μ
  have mem : x ∈ S := by
    apply hs χ p hp x
    · refine (hc x).2 ⟨xo,ok,fun z hz h => ?_⟩
      have zo := xo.mem hz
      exact (not_le_of_gt (ZFSet.rank_lt_of_mem hz) (rx.symm ▸ min z zo h))
    · intro y hy
      obtain ⟨yo,hy,hmin⟩ := (hc y).1 hy
      have e : μ = y.1.rank := le_antisymm (min y yo hy) (le_of_not_gt fun hlt => by
        have hm : x.1 ∈ y.1 := (ordinal_rank_eq yo) ▸ mem_ordinal.2 ⟨μ,hlt,hx.symm⟩
        exact hmin x hm ok)
      exact Subtype.ext ((ordinal_rank_eq yo).symm.trans ((congrArg ordinal e.symm).trans hx.symm))
  exact ⟨x,mem,xo,ok⟩

/-- A finite tuple of ordinal witnesses can be chosen in every definably closed
set containing the parameters. -/
theorem exists_ordinals_mem {S : Set W} (tr : Transitive W) (hs : DefinablyClosed S)
    (n : ℕ) {ι : Type} (φ : Fml (ι ⊕ Fin n)) (p : ι → W) (hp : ∀ i, p i ∈ S)
    (ord : ∀ t : Fin n → W, φ.Realize (Sum.elim p t) → ∀ i, (t i).1.IsOrdinal)
    (ex : ∃ t : Fin n → W, φ.Realize (Sum.elim p t)) :
    ∃ t : Fin n → W, (∀ i, t i ∈ S) ∧ φ.Realize (Sum.elim p t) := by
  induction n generalizing ι with
  | zero => exact ⟨ex.choose,fun i => i.elim0,ex.choose_spec⟩
  | succ n ih =>
    let f : (ι ⊕ Fin (n+1)) → ((ι ⊕ Unit) ⊕ Fin n) :=
      Sum.elim (Sum.inl ∘ Sum.inl) (Fin.cases (Sum.inl (Sum.inr ())) Sum.inr)
    let ψ := φ.relabel f
    have hψ (x : W) (t : Fin n → W) :
        ψ.Realize (Sum.elim (extend p x) t) ↔ φ.Realize (Sum.elim p (Fin.cons x t)) := by
      rw [Language.Formula.realize_relabel]
      have e : Sum.elim (extend p x) t ∘ f = Sum.elim p (Fin.cons x t) := by
        funext i
        rcases i with i | i
        · rfl
        · exact Fin.cases rfl (fun _ => rfl) i
      rw [e]
    obtain ⟨v,hv⟩ := ex
    have ok : ψ.Realize (Sum.elim (extend p (v 0)) (Fin.tail v)) :=
      (hψ _ _).2 (by simpa only [Fin.cons_self_tail] using hv)
    obtain ⟨x,hx,_,hφ⟩ := exists_ordinal_mem tr hs (ψ.iExs (Fin n)) p hp
      ⟨v 0,ord v hv 0,Language.Formula.realize_iExs.2 ⟨Fin.tail v,ok⟩⟩
    obtain ⟨t,ht,h⟩ := ih ψ (extend p x) (Sum.forall.2 ⟨hp,fun _ => hx⟩)
      (fun t h i => ord (Fin.cons x t) ((hψ x t).1 h) i.succ) (Language.Formula.realize_iExs.1 hφ)
    exact ⟨Fin.cons x t,Fin.cases hx ht,(hψ x t).1 h⟩

end
end Square.Jensen.Hull
