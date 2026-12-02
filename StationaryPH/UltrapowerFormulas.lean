import StationaryPH.Forcing.ModelChoice
import StationaryPH.Forcing.SetOperations

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {A B I : Type} {K : Type u} {v : K → ZFSet.{u}}

def withValues [Finite I] (φ : Fml (B ⊕ I)) (x : A) (b : B → A) (g : I → A) : Fml A :=
  ((Language.BoundedFormula.iInf fun i : I => isValue (Sum.inr i) (Sum.inl (g i)) (Sum.inl x)) ⊓
    φ.relabel (Sum.map b id) : Fml (A ⊕ I)).iExs I

private theorem realize_bigAnd [Finite I] (ρ : A → M) (φ : I → Fml A) :
    (Language.BoundedFormula.iInf φ).Realize ρ default ↔ ∀ a, (φ a).Realize ρ :=
  Language.BoundedFormula.realize_iInf

theorem realize_withValues [Finite I] (hM : SeparationReplacement M) (φ : Fml (B ⊕ I)) (ρ : A → M)
    (x : A) (b : B → A) (g : I → A) :
    (withValues φ x b g).Realize ρ ↔ φ.Realize (Sum.elim (ρ ∘ b)
      (fun i => ⟨valueAt (ρ (g i)).1 (ρ x).1,valueAt_mem_model hM (ρ (g i)).2 (ρ x).2⟩)) := by
  rw [withValues,Language.Formula.realize_iExs]
  let y (i : I) : M := ⟨_,valueAt_mem_model hM (ρ (g i)).2 (ρ x).2⟩
  have eval (a : I → M) :
      Language.Formula.Realize (Language.BoundedFormula.iInf (fun i : I => isValue (Sum.inr i) (Sum.inl (g i)) (Sum.inl x))) (Sum.elim ρ a) ↔ a = y := by
    rw [Language.Formula.Realize,realize_bigAnd]
    simp only [realize_isValue hM.transitive,Sum.elim_inl,Sum.elim_inr]
    exact ⟨fun h => funext fun i => Subtype.ext (h i),fun h i => h ▸ rfl⟩
  have env (a : I → M) : (Sum.elim ρ a) ∘ Sum.map b id = Sum.elim (ρ ∘ b) a := by
    funext s; cases s <;> rfl
  simp only [Language.Formula.realize_inf,eval,Language.Formula.realize_relabel,env,exists_eq_left]
  rfl

def atPoint (hM : SeparationReplacement M) (f : InternalFunction M v) (x : K) : M :=
  ⟨f.1 x,hM.transitive (show ZFSet.range f.1 ∈ M from graphRange_graph v f.1 ▸ hM.range_mem f.2)
    (ZFSet.mem_range.2 ⟨x,rfl⟩)⟩

theorem truthSet [Finite I] (M₀ : ZFCMinus M) (ops : SeparationReplacement M) (hK : ZFSet.range v ∈ M)
    (hv : Function.Injective v) (φ : Fml I) (f : I → InternalFunction M v) :
    subsetCode v {x | φ.Realize (fun i => atPoint ops (f i) x)} ∈ M := by
  let ρ (i : I) : M := ⟨graph v (f i).1,(f i).2⟩
  let ψ := withValues (φ.relabel (Sum.inr : I → Empty ⊕ I)) (Sum.inl ()) Empty.elim Sum.inr
  let S := {x | φ.Realize fun i => atPoint ops (f i) x}
  have he : (ZFSet.range v).sep (fun z => ∃ x ∈ S, v x = z) = subsetCode v S := by
    apply ZFSet.ext; intro z
    rw [ZFSet.mem_sep,mem_subsetCode]; exact ⟨And.right,fun h => ⟨ZFSet.mem_range.2 ⟨h.choose,h.choose_spec.2⟩,h⟩⟩
  rw [← he]
  apply M₀.toSeparation.sep_mem M₀.transitive ψ ρ hK
  intro z hz
  obtain ⟨x,hx⟩ := ZFSet.mem_range.1 hz
  rw [show ψ = _ from rfl,realize_withValues ops,Language.Formula.realize_relabel]
  have hval (i : I) : valueAt (ρ i).1 z.1 = (f i).1 x := hx ▸ valueAt_graph hv x
  have henv : (fun i => (⟨valueAt (ρ i).1 z.1,valueAt_mem_model ops (ρ i).2 z.2⟩ : M)) =
      fun i => atPoint ops (f i) x := funext fun i => Subtype.ext (hval i)
  change φ.Realize (fun i => (⟨valueAt (ρ i).1 z.1,_⟩ : M)) ↔ _
  rw [henv]
  exact ⟨fun h => ⟨x,h,hx⟩,fun ⟨y,hy,he⟩ => hv (he.trans hx.symm) ▸ hy⟩

theorem skolem [Finite I] (M₀ : ZFCMinus M) (ops : SeparationReplacement M) (hK : ZFSet.range v ∈ M)
    (hv : Function.Injective v) (φ : Fml (Unit ⊕ I)) (f : I → InternalFunction M v) :
    ∃ g : InternalFunction M v, ∀ x : K,
      (∃ z : M, φ.Realize (Sum.elim (fun _ => z) (fun i => atPoint ops (f i) x))) →
      φ.Realize (Sum.elim (fun _ => atPoint ops g x) (fun i => atPoint ops (f i) x)) := by
  let ρ (i : I) : M := ⟨graph v (f i).1,(f i).2⟩
  let d : M := ⟨ZFSet.range v,hK⟩
  let ψ : Fml (Unit ⊕ (Unit ⊕ I)) :=
    ((allSets (fun l z => (withValues φ (l (Sum.inl ())) (fun _ => z)
      (fun i => l (Sum.inr (Sum.inr i)))).not)).not).imp
    (withValues φ (Sum.inl ()) (fun _ => Sum.inr (Sum.inl ())) (fun i => Sum.inr (Sum.inr i)))
  let values (x : M) (i : I) : M := ⟨valueAt (ρ i).1 x.1,valueAt_mem_model ops (ρ i).2 x.2⟩
  let R (x y : M) := φ.Realize (Sum.elim (fun _ => y) (values x))
  have hr (x y : M) : ψ.Realize (relationEnv x y ρ) ↔ ((∃ z, R x z) → R x y) := by
    simp only [ψ,Language.Formula.realize_imp,Language.Formula.realize_not,realize_allSets,realize_withValues ops,
      extend,relationEnv,Sum.elim_inl,Sum.elim_inr,not_forall,not_not]
    rfl
  obtain ⟨g,hg,hw⟩ := M₀.uniformize ψ ρ d (fun x _ => by
    by_cases h : ∃ z, R x z
    · exact ⟨h.choose,(hr x _).2 (fun _ => h.choose_spec)⟩
    · exact ⟨⟨∅,M₀.empty_mem⟩,(hr x _).2 (fun h' => (h h').elim)⟩)
  let index (x : K) : d.1.toSet := ⟨v x,ZFSet.mem_range.2 ⟨x,rfl⟩⟩
  have hsurj : Function.Surjective index := by
    intro z; obtain ⟨x,hx⟩ := ZFSet.mem_range.1 z.2; exact ⟨x,Subtype.ext hx⟩
  have he : graph v (fun x => (g (index x)).1) = graph Subtype.val (fun x => (g x).1) := by
    apply ZFSet.ext; intro z; rw [graph,graph,ZFSet.mem_range,ZFSet.mem_range]
    exact ⟨fun ⟨x,h⟩ => ⟨index x,h⟩,fun ⟨y,h⟩ => by obtain ⟨x,rfl⟩ := hsurj y; exact ⟨x,h⟩⟩
  let F : InternalFunction M v := ⟨_,he.symm ▸ hg⟩
  refine ⟨F,fun x hx => ?_⟩
  let s : M := ⟨v x,M₀.transitive hK (index x).2⟩
  have heval : values s = fun i => atPoint ops (f i) x :=
    funext fun i => Subtype.ext (valueAt_graph hv x)
  have H := (hr s _).1 (hw (index x))
  unfold R at H
  rw [heval] at H
  exact H hx

end
end Forcing.SetFormula
