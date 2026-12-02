import StationaryPH.Square.LeastHull

namespace Square.Jensen.Hull
open Set FirstOrder Forcing Forcing.SetFormula
open Constructible (ordinal)
universe u
noncomputable section

def Elementary (β : Ordinal.{u}) (S : Set ZFSet.{u}) : Prop :=
  ∃ j : S ↪ₑ[setLanguage] (level β).toSet, ∀ x, (j x).1 = x.1

theorem Elementary.subset {β : Ordinal.{u}} {S : Set ZFSet.{u}} (h : Elementary β S) : S ⊆ (level β).toSet :=
  fun x hx => by
    have e : (h.choose ⟨x,hx⟩).1 = x := h.choose_spec _
    exact e ▸ (h.choose ⟨x,hx⟩).2

theorem Elementary.definablyClosed {β : Ordinal.{u}} {S : Set ZFSet.{u}} (h : Elementary β S) :
    DefinablyClosed {x : (level β).toSet | x.1 ∈ S} := by
  obtain ⟨j,inc⟩ := h
  intro ι φ p hp x hx un
  let r (i) : S := ⟨(p i).1,hp i⟩
  have e : j ∘ r = p := funext (fun i => Subtype.ext (inc (r i)))
  have ex : (φ.iExs Unit).Realize (j ∘ r) := e ▸ Language.Formula.realize_iExs.2 ⟨fun _ => x,hx⟩
  obtain ⟨v,hv⟩ := Language.Formula.realize_iExs.1 ((j.map_formula _ r).1 ex)
  have eq : j ∘ Sum.elim r v = extend p (j (v ())) := by
    funext i; rcases i with i | ⟨⟩
    · exact congrFun e i
    · rfl
  have H := (j.map_formula φ (Sum.elim r v)).2 hv
  rw [eq] at H
  rw [← un _ H]
  change (j (v ())).1 ∈ S
  rw [inc]
  exact (v ()).2

private def incl {S W : Set ZFSet.{u}} (sub : S ⊆ W) : S ↪[setLanguage] W where
  toFun x := ⟨x.1,sub x.2⟩
  inj' := fun _ _ e => Subtype.ext (congrArg (fun t : W => t.1) e)
  map_fun' := fun {_} f => nomatch f
  map_rel' := fun {_} R => by cases R; intro _; rfl

theorem elementary_of_exists_mem {β : Ordinal.{u}} (S : Set ZFSet.{u}) (sub : S ⊆ (level β).toSet)
    (choose : ∀ (n : ℕ) (φ : Fml (Fin n ⊕ Unit)) (p : Fin n → (level β).toSet), (∀ i, (p i).1 ∈ S) →
      (∃ x : (level β).toSet, φ.Realize (extend p x)) → ∃ x : (level β).toSet, x.1 ∈ S ∧ φ.Realize (extend p x)) :
    Elementary β S := by
  let j := incl sub
  apply Exists.intro (j.toElementaryEmbedding ?_) (fun _ => rfl)
  intro n φ r a ha
  let i : Empty ⊕ Fin (n+1) → Fin n ⊕ Unit := Sum.elim Empty.elim
    (Fin.lastCases (Sum.inr ()) (fun k => Sum.inl k))
  let χ := φ.toFormula.relabel i
  let p := j ∘ r
  have iff (b : (level β).toSet) : χ.Realize (extend p b) ↔ φ.Realize default (Fin.snoc p b) := by
    rw [Language.Formula.realize_relabel,Language.BoundedFormula.realize_toFormula]
    have e : (extend p b ∘ i) ∘ Sum.inr = Fin.snoc p b := by
      funext k; refine Fin.lastCases ?_ (fun t => ?_) k
      · simp [i,extend]
      · simp [i,extend]
    rw [e,Unique.eq_default ((extend p b ∘ i) ∘ Sum.inl)]
  obtain ⟨b,hb,H⟩ := choose n χ p (fun i => (r i).2) ⟨a,(iff a).2 ha⟩
  exact ⟨⟨b.1,hb⟩,(iff b).1 H⟩

theorem elementary_of_definablyClosed {β : Ordinal.{u}} (S : Set ZFSet.{u}) (sub : S ⊆ (level β).toSet)
    (h : DefinablyClosed {x : (level β).toSet | x.1 ∈ S}) : Elementary β S :=
  elementary_of_exists_mem S sub (fun _ φ p hp ex => exists_mem h φ p hp ex)

theorem elementary_intersection (β : Ordinal.{u}) (F : Set (Set ZFSet.{u}))
    (hF : ∀ S ∈ F, Elementary β S) : Elementary β {x | x ∈ level β ∧ ∀ S ∈ F, x ∈ S} := by
  apply elementary_of_definablyClosed _ (fun _ h => h.1)
  intro ι φ p hp x hx un
  exact ⟨x.2,fun S hS => (hF S hS).definablyClosed φ p (fun i => (hp i).2 S hS) x hx un⟩

/-- X ∩ α is an initial segment of α. -/
def Initial (α : Ordinal.{u}) (X : Set ZFSet.{u}) : Prop :=
  ∀ γ < α, ordinal γ ∈ X → ∀ δ < γ, ordinal δ ∈ X

/-- The least X elementary in Jβ with T ⊆ X and X ∩ α an initial segment. -/
def hull (β α : Ordinal.{u}) (T : Set ZFSet.{u}) : Set ZFSet.{u} :=
  {x | x ∈ level β ∧ ∀ X, Elementary β X ∧ T ⊆ X ∧ Initial α X → x ∈ X}

theorem hull_elementary (β α : Ordinal.{u}) (T : Set ZFSet.{u}) : Elementary β (hull β α T) :=
  elementary_intersection β {X | Elementary β X ∧ T ⊆ X ∧ Initial α X} (fun _ h => h.1)

theorem subset_hull {β : Ordinal.{u}} (α : Ordinal.{u}) {T : Set ZFSet.{u}} (h : T ⊆ (level β).toSet) :
    T ⊆ hull β α T := fun _ hx => ⟨h hx,fun _ hX => hX.2.1 hx⟩

theorem hull_least {β α : Ordinal.{u}} {T X : Set ZFSet.{u}} (el : Elementary β X) (ht : T ⊆ X)
    (hi : Initial α X) : hull β α T ⊆ X := fun _ hx => hx.2 X ⟨el,ht,hi⟩

theorem hull_initial (β α : Ordinal.{u}) (T : Set ZFSet.{u}) : Initial α (hull β α T) := by
  intro γ hγ h δ hδ
  have below := Constructible.mem_ordinal.2 ⟨δ,hδ,rfl⟩
  exact ⟨level_transitive β _ h.1 below,fun X hX => hX.2.2 γ hγ (h.2 X hX) δ hδ⟩

end
end Square.Jensen.Hull
