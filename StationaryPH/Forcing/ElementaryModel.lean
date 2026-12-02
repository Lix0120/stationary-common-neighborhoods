import StationaryPH.Forcing.ExtensionChoice

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {M N : Set ZFSet.{u}}

/-- Universal closure of a formula with an arbitrary type of free variables. -/
theorem valid_of_elementary (j : M ↪ₑ[setLanguage] N) (a : M) {α : Type} (φ : Fml α)
    (h : ∀ ρ : α → M, φ.Realize ρ) : ∀ ρ : α → N, φ.Realize ρ := by
  classical
  let S := φ.freeVarFinset
  let ψ : Fml S := φ.restrictFreeVar id
  let θ : Fml Empty := (ψ.relabel (Sum.inr : S → Empty ⊕ S)).iAlls S
  have eqn {T : Set ZFSet.{u}} (ρ : α → T) (f : S → T) (hf : ∀ b, f b = ρ b) :
      ψ.Realize f ↔ φ.Realize ρ := Language.BoundedFormula.realize_restrictFreeVar ρ hf
  have allIff {T : Set ZFSet.{u}} : θ.Realize (Empty.elim : Empty → T) ↔ ∀ f : S → T, ψ.Realize f := by
    simp only [θ,Language.Formula.realize_iAlls,Language.Formula.realize_relabel,Function.comp_def,Sum.elim_inr]
  have hm := allIff.2 (fun f : S → M => by
    let ρ (b : α) : M := if hS : b ∈ S then f ⟨b,hS⟩ else a
    exact (eqn ρ f (fun b => by simp [ρ,b.2])).2 (h ρ))
  have ht := (j.map_formula θ (Empty.elim : Empty → M)).2 hm
  have he : (j ∘ (Empty.elim : Empty → M)) = Empty.elim := by funext x; exact x.elim
  rw [he] at ht
  intro ρ
  exact (eqn ρ (ρ ∘ Subtype.val) (fun _ => rfl)).1 (allIff.1 ht _)

private def sepSchema {α : Type} (φ : Fml (Unit ⊕ α)) : Fml α :=
  allSets fun i a => exSets fun k b => allSets fun l x =>
    (isMem x (l b)).iff (isMem x (l (k a)) ⊓ φ.relabel (Sum.elim (fun _ => x) (l ∘ k ∘ i)))

private theorem realize_sepSchema {T : Set ZFSet.{u}} {α : Type} (φ : Fml (Unit ⊕ α)) (ρ : α → T) :
    (sepSchema φ).Realize ρ ↔ ∀ a : T, ∃ b : T, ∀ x : T,
      x.1 ∈ b.1 ↔ x.1 ∈ a.1 ∧ φ.Realize (Sum.elim (fun _ => x) ρ) := by
  simp only [sepSchema,realize_allSets,realize_exSets,Language.Formula.realize_iff,Language.Formula.realize_inf,
    realize_isMem,Language.Formula.realize_relabel,extend,Function.comp_def,Sum.elim_inl,Sum.elim_inr]
  refine forall_congr' fun a => exists_congr fun b => forall_congr' fun x => iff_congr Iff.rfl (and_congr_right (fun _ => ?_))
  apply iff_of_eq; congr 1; funext t; cases t <;> rfl

private def collectSchema {α : Type} (φ : Fml (Unit ⊕ (Unit ⊕ α))) : Fml α :=
  allSets fun i a => (allSets fun k x => (isMem x (k a)).imp (exSets fun l y => applyRelation φ (l x) y (l ∘ k ∘ i))).imp
    (exSets fun k b => allSets fun l x => (isMem x (l (k a))).imp
      (exSets fun m y => isMem y (m (l b)) ⊓ applyRelation φ (m x) y (m ∘ l ∘ k ∘ i)))

private theorem realize_collectSchema {T : Set ZFSet.{u}} {α : Type} (φ : Fml (Unit ⊕ (Unit ⊕ α))) (ρ : α → T) :
    (collectSchema φ).Realize ρ ↔ ∀ a : T, (∀ x : T, x.1 ∈ a.1 → ∃ y : T, φ.Realize (relationEnv x y ρ)) →
      ∃ b : T, ∀ x : T, x.1 ∈ a.1 → ∃ y : T, y.1 ∈ b.1 ∧ φ.Realize (relationEnv x y ρ) := by
  simp only [collectSchema,realize_allSets,realize_exSets,Language.Formula.realize_imp,Language.Formula.realize_inf,
    realize_isMem,realize_applyRelation,extend,Function.comp_def,Sum.elim_inl,Sum.elim_inr]

private def unionF {α : Type} (y a : α) : Fml α :=
  allSets fun i z => (isMem z (i y)).iff (exIn (i a) fun k x => isMem (k z) x)

private theorem realize_unionF {T : Set ZFSet.{u}} (ht : Transitive T) {α : Type} (ρ : α → T) (y a : α) :
    (unionF y a).Realize ρ ↔ (ρ y).1 = ZFSet.sUnion (ρ a).1 := by
  simp only [unionF,realize_allSets,Language.Formula.realize_iff,realize_isMem,realize_exIn ht,
    extend,Sum.elim_inl,Sum.elim_inr,exists_prop,← ZFSet.mem_sUnion]
  exact ⟨ext_on (fun _ => ht (ρ y).2) (fun _ hz => by obtain ⟨b,hb,hy⟩ := ZFSet.mem_sUnion.1 hz; exact ht (ht (ρ a).2 hb) hy),
    fun H _ => H ▸ Iff.rfl⟩

/-- A transitive elementary extension containing ω satisfies ZF⁻ with Collection. -/
theorem ZFMinus.ofElementary (modM : ZFMinus M) (j : M ↪ₑ[setLanguage] N) (tn : Transitive N) (hω : ZFSet.omega ∈ N) :
    ZFMinus N where
  transitive := tn
  infinity := hω
  empty_mem := tn hω ZFSet.omega_zero
  separate := fun φ ρ => (realize_sepSchema φ ρ).1
    (valid_of_elementary j ⟨_,modM.empty_mem⟩ (sepSchema φ) (fun x => (realize_sepSchema _ _).2 (modM.separate φ x)) ρ)
  collect := fun φ ρ => (realize_collectSchema φ ρ).1
    (valid_of_elementary j ⟨_,modM.empty_mem⟩ (collectSchema φ) (fun x => (realize_collectSchema _ _).2 (modM.collect φ x)) ρ)
  pair_mem := by
    intro a b ha hb
    let φ : Fml Bool := exSets fun i z => isUnorderedPair z (i false) (i true)
    have H {T : Set ZFSet.{u}} (ht : Transitive T) (ρ : Bool → T) :
        φ.Realize ρ ↔ ∃ z : T, z.1 = ({(ρ false).1,(ρ true).1} : ZFSet) := by
      simp only [φ,realize_exSets,realize_isUnorderedPair ht,extend,Sum.elim_inl,Sum.elim_inr]
    obtain ⟨z,he⟩ := (H tn (Bool.rec (⟨a,ha⟩ : N) ⟨b,hb⟩)).1 (valid_of_elementary j ⟨_,modM.empty_mem⟩ φ
      (fun ρ => (H modM.transitive ρ).2 ⟨⟨_,modM.pair_mem (ρ false).2 (ρ true).2⟩,rfl⟩) _)
    exact he ▸ z.2
  union_mem := by
    intro a ha
    let φ : Fml Unit := exSets fun i z => unionF z (i ())
    have H {T : Set ZFSet.{u}} (ht : Transitive T) (ρ : Unit → T) :
        φ.Realize ρ ↔ ∃ z : T, z.1 = ZFSet.sUnion (ρ ()).1 := by
      simp only [φ,realize_exSets,realize_unionF ht,extend,Sum.elim_inl,Sum.elim_inr]
    obtain ⟨z,he⟩ := (H tn (fun _ => (⟨a,ha⟩ : N))).1 (valid_of_elementary j ⟨_,modM.empty_mem⟩ φ
      (fun ρ => (H modM.transitive ρ).2 ⟨⟨_,modM.union_mem (ρ ()).2⟩,rfl⟩) _)
    exact he ▸ z.2

end
end Forcing.SetFormula
