import StationaryPH.Forcing.ModelCollapse
import StationaryPH.UltrapowerCollapse

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {W : Set ZFSet.{u}} {α β : Type}

def applyRelation (φ : Fml (Unit ⊕ (Unit ⊕ β))) (x y : α) (p : β → α) : Fml α :=
  φ.relabel (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) p))

abbrev relationEnv (x y : W) (p : β → W) := Sum.elim (fun _ : Unit => x) (Sum.elim (fun _ : Unit => y) p)

theorem realize_applyRelation (φ : Fml (Unit ⊕ (Unit ⊕ β))) (ρ : α → W) (x y : α) (p : β → α) :
    (applyRelation φ x y p).Realize ρ ↔ φ.Realize (relationEnv (ρ x) (ρ y) (ρ ∘ p)) := by
  rw [applyRelation,Language.Formula.realize_relabel]
  have he : ρ ∘ Sum.elim (fun _ : Unit => x) (Sum.elim (fun _ : Unit => y) p) = relationEnv (ρ x) (ρ y) (ρ ∘ p) := by
    funext i; rcases i with ⟨⟩ | (⟨⟩ | b) <;> rfl
  rw [he]

def leastWitness (φ : Fml (Unit ⊕ (Unit ⊕ β))) (x y o e : α) (p : β → α) : Fml α :=
  applyRelation φ x y p ⊓ exIn o fun i ξ => hasEdge (i e) ξ (i y) ⊓
    allIn ξ fun l η => allSets fun t z =>
      (hasEdge (t (l (i e))) (t η) z).imp
        (applyRelation φ (t (l (i x))) z (t ∘ l ∘ i ∘ p)).not

theorem realize_leastWitness (hW : Transitive W) (φ : Fml (Unit ⊕ (Unit ⊕ β)))
    (ρ : α → W) (x y o e : α) (p : β → α) :
    (leastWitness φ x y o e p).Realize ρ ↔ φ.Realize (relationEnv (ρ x) (ρ y) (ρ ∘ p)) ∧
      ∃ ξ ∈ (ρ o).1, ZFSet.pair ξ (ρ y).1 ∈ (ρ e).1 ∧
        ∀ η ∈ ξ, ∀ z : W, ZFSet.pair η z.1 ∈ (ρ e).1 → ¬φ.Realize (relationEnv (ρ x) z (ρ ∘ p)) := by
  simp only [leastWitness,Language.Formula.realize_inf,realize_applyRelation,realize_exIn hW,
    realize_hasEdge hW,realize_allIn hW,realize_allSets,Language.Formula.realize_imp,Language.Formula.realize_not,
    extend,Function.comp_def,Sum.elim_inl,Sum.elim_inr,exists_prop]

private theorem least_exists_unique (M : ZFCMinus W) (R : W → W → Prop)
    (D B o : W) (ho : o.1.IsOrdinal) (e : o.1.toSet ≃ B.1.toSet)
    (hB : ∀ x : W, x.1 ∈ D.1 → ∃ y : W, y.1 ∈ B.1 ∧ R x y)
    (x : W) (hx : x.1 ∈ D.1) :
    let E := graph (fun ξ : o.1.toSet => ξ.1) (fun ξ => (e ξ).1)
    ∃! y : W, R x y ∧ ∃ ξ ∈ o.1, ZFSet.pair ξ y.1 ∈ E ∧
      ∀ η ∈ ξ, ∀ z : W, ZFSet.pair η z.1 ∈ E → ¬ R x z := by
  let elt (ξ : o.1.toSet) : W := ⟨(e ξ).1,M.transitive B.2 (e ξ).2⟩
  let S := {ξ : o.1.toSet | R x (elt ξ)}
  obtain ⟨y,hy,hr⟩ := hB x hx
  have hS : S.Nonempty := ⟨e.symm ⟨y.1,hy⟩,by simpa [S,elt] using hr⟩
  obtain ⟨ξ,hξ,hmin⟩ := (InvImage.wf (fun ξ : o.1.toSet => ξ.1) ZFSet.mem_wf).has_min S hS
  refine ⟨elt ξ,⟨hξ,ξ.1,ξ.2,pair_mem_graph.2 ⟨ξ,rfl,rfl⟩,?_⟩,?_⟩
  · intro η hη z hpair hz
    obtain ⟨i,hi,hz'⟩ := pair_mem_graph.1 hpair
    have hri : R x (elt i) := (Subtype.ext hz'.symm : z = elt i) ▸ hz
    exact hmin i hri (show i.1 ∈ ξ.1 from hi.symm ▸ hη)
  · rintro z ⟨hz,η,hη,hpair,hsmall⟩
    obtain ⟨i,rfl,hi⟩ := pair_mem_graph.1 hpair
    have he : z = elt i := Subtype.ext hi.symm
    rcases ZFSet.IsOrdinal.mem_trichotomous (ho.mem i.2) (ho.mem ξ.2) with H | H | H
    · exact (hmin i (show R x (elt i) from he ▸ hz) H).elim
    · exact he.trans (congrArg elt (Subtype.ext H))
    · exact (hsmall ξ.1 H (elt ξ) (pair_mem_graph.2 ⟨ξ,rfl,rfl⟩) hξ).elim

/-- An internally definable total relation has a choice function in the model. -/
theorem ZFCMinus.uniformize (M : ZFCMinus W) (φ : Fml (Unit ⊕ (Unit ⊕ β))) (ρ : β → W) (D : W)
    (ht : ∀ x : W, x.1 ∈ D.1 → ∃ y : W, φ.Realize (relationEnv x y ρ)) :
    ∃ f : D.1.toSet → W, graph Subtype.val (fun x => (f x).1) ∈ W ∧
      ∀ x : D.1.toSet, φ.Realize (relationEnv ⟨x.1,M.transitive D.2 x.2⟩ (f x) ρ) := by
  let R (x y : W) := φ.Realize (relationEnv x y ρ)
  obtain ⟨B,hB⟩ := M.collect φ ρ D ht
  obtain ⟨o,ho,e,he⟩ := M.wellOrder B
  let E : W := ⟨_,he⟩
  let P (x y : W) := R x y ∧ ∃ ξ ∈ o.1, ZFSet.pair ξ y.1 ∈ E.1 ∧
    ∀ η ∈ ξ, ∀ z : W, ZFSet.pair η z.1 ∈ E.1 → ¬ R x z
  have h (x : D.1.toSet) : ∃! y : W, P ⟨x.1,M.transitive D.2 x.2⟩ y :=
    least_exists_unique M R D B o ho e hB _ x.2
  choose f hf hu using h
  let θ : β ⊕ Bool → W := Sum.elim ρ (Bool.rec E o)
  let ψ : Fml (Unit ⊕ (Unit ⊕ (β ⊕ Bool))) :=
    (allSets fun i y => (isPair (i (Sum.inr (Sum.inl ()))) (i (Sum.inl ())) y ⊓
      leastWitness φ (i (Sum.inl ())) y (i (Sum.inr (Sum.inr (Sum.inr true))))
        (i (Sum.inr (Sum.inr (Sum.inr false)))) (fun b => i (Sum.inr (Sum.inr (Sum.inl b))))).not).not
  let F (x : D.1.toSet) : W := ⟨ZFSet.pair x.1 (f x).1,M.pairCode_mem (M.transitive D.2 x.2) (f x).2⟩
  refine ⟨f,replacement M.transitive M.toSeparation M.toCollection ψ θ D F ?_,fun x => (hf x).1⟩
  intro x z
  simp only [ψ,Language.Formula.realize_not,realize_allSets,Language.Formula.realize_inf,
    realize_isPair M.transitive,realize_leastWitness M.transitive,extend,Sum.elim_inl,Sum.elim_inr,not_forall,not_not]
  constructor
  · rintro ⟨y,hz,hy⟩
    exact Subtype.ext (hz.trans (congrArg (fun v : W => ZFSet.pair x.1 v.1) (hu x y hy)))
  · rintro rfl
    exact ⟨f x,rfl,hf x⟩

/-- Choice functions for members of a family in a transitive model of ZFC minus Power Set. -/
theorem ZFCMinus.choiceFunctions (M : ZFCMinus W) : NormalMUltrafilter.ChoiceFunctions W := by
  intro a ha
  let φ : Fml (Unit ⊕ (Unit ⊕ Unit)) := (exIn (Sum.inl ()) (fun _ _ => ⊤)).imp
    (isMem (Sum.inr (Sum.inl ())) (Sum.inl ()))
  have hv (x y : W) : φ.Realize (relationEnv x y (fun _ : Unit => (⟨∅,M.empty_mem⟩ : W))) ↔
      x.1.Nonempty → y.1 ∈ x.1 := by
    simp only [φ,Language.Formula.realize_imp,realize_exIn M.transitive,Language.Formula.realize_top,
      realize_isMem,relationEnv,Sum.elim_inl,Sum.elim_inr,exists_prop,and_true]; rfl
  obtain ⟨f,hf,hh⟩ := M.uniformize φ (fun _ => (⟨∅,M.empty_mem⟩ : W)) ⟨a,ha⟩ (fun x _ => by
    by_cases hx : x.1.Nonempty
    · obtain ⟨y,hy⟩ := hx
      exact ⟨⟨y,M.transitive x.2 hy⟩,(hv _ _).2 (fun _ => hy)⟩
    · exact ⟨⟨∅,M.empty_mem⟩,(hv _ _).2 (fun hn => (hx hn).elim)⟩)
  exact ⟨fun x => (f x).1,hf,fun x => (hv _ _).1 (hh x)⟩

end
end Forcing.SetFormula
