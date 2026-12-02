import StationaryPH.Forcing.Formula

namespace Forcing.SetFormula
open Set FirstOrder
universe u v
variable {P : Type u} {α : Type v} {T : Set (Name P)} {G : Set P}

def interpretations (T : Set (Name P)) (G : Set P) : Set ZFSet.{u} :=
  range (fun a : T => a.val.val G)

noncomputable def interpret (T : Set (Name P)) (G : Set P) (a : T) : interpretations T G :=
  ⟨a.val.val G, a,rfl⟩

theorem interpret_surjective : Function.Surjective (interpret T G) := by
  rintro ⟨y,⟨a,ha⟩⟩
  exact ⟨a,Subtype.ext ha⟩

private theorem realize_nameOf {n : ℕ} (v : α → T) (xs : Fin n → T)
    (t : setLanguage.Term (α ⊕ Fin n)) :
    (t.realize (Sum.elim (interpret T G ∘ v) (interpret T G ∘ xs))).val = (nameOf v xs t).val G := by
  rw [realize_term]
  unfold nameOf
  cases varOf t <;> rfl

variable [Preorder P]

/-- The generic filter meets the deciding sets for implication and universal quantification. -/
structure MeetsDeciders (α : Type v) (T : Set (Name P)) (G : Set P) : Prop where
  imp : ∀ {n} (φ ψ : setLanguage.BoundedFormula α n) (v : α → T) (xs : Fin n → T),
    (G ∩ impDeciders φ ψ v xs).Nonempty
  all : ∀ {n} (φ : setLanguage.BoundedFormula α (n+1)) (v : α → T) (xs : Fin n → T),
    (G ∩ allDeciders φ v xs).Nonempty

/-- The truth lemma for all first-order formulas in the language of set theory. -/
theorem realize_iff_forces (hT : HereditaryNames T) (hG : AtomicGeneric T G)
    (hD : MeetsDeciders α T G) {n} (φ : setLanguage.BoundedFormula α n) (v : α → T) (xs : Fin n → T) :
    φ.Realize (interpret T G ∘ v) (interpret T G ∘ xs) ↔ ∃ p ∈ G, Forces T φ v xs p := by
  induction φ with
  | falsum => exact ⟨False.elim,fun ⟨_,_,h⟩ => h⟩
  | equal s t =>
    rw [Language.BoundedFormula.Realize,Subtype.ext_iff,realize_nameOf,realize_nameOf]
    exact hG.eq_iff hT (Sum.elim v xs (varOf s)).prop (Sum.elim v xs (varOf t)).prop
  | rel R t =>
    cases R
    let env := Sum.elim (interpret T G ∘ v) (interpret T G ∘ xs)
    change ((t 0).realize env).val ∈ ((t 1).realize env).val ↔ _
    dsimp only [env]
    rw [realize_nameOf,realize_nameOf]
    exact hG.mem_iff hT (Sum.elim v xs (varOf (t 0))).prop (Sum.elim v xs (varOf (t 1))).prop
  | imp φ ψ ihφ ihψ =>
    rw [Language.BoundedFormula.Realize,ihφ xs,ihψ xs]
    constructor
    · intro h
      obtain ⟨p,hp,hf | ⟨hφ,hn⟩⟩ := hD.imp φ ψ v xs
      · exact ⟨p,hp,hf⟩
      · obtain ⟨q,hq,hψ⟩ := h ⟨p,hp,hφ⟩
        obtain ⟨r,_,hrp,hrq⟩ := hG.dir p hp q hq
        exact (hn r hrp (forces_mono T ψ v xs hrq hψ)).elim
    · rintro ⟨p,hp,himp⟩ ⟨q,hq,hφ⟩
      obtain ⟨r,hr,hrp,hrq⟩ := hG.dir p hp q hq
      exact ⟨r,hr,himp r hrp (forces_mono T φ v xs hrq hφ)⟩
  | all φ ih =>
    rw [Language.BoundedFormula.Realize]
    have hreal (a : T) := ih (Fin.snoc xs a)
    simp only [Fin.comp_snoc] at hreal
    constructor
    · intro h
      obtain ⟨p,hp,hf | ⟨a,hn⟩⟩ := hD.all φ v xs
      · exact ⟨p,hp,hf⟩
      · obtain ⟨q,hq,hφ⟩ := (hreal a).1 (h _)
        obtain ⟨r,_,hrp,hrq⟩ := hG.dir p hp q hq
        exact (hn r hrp (forces_mono T φ v _ hrq hφ)).elim
    · rintro ⟨p,hp,hf⟩ x
      obtain ⟨a,rfl⟩ := interpret_surjective x
      exact (hreal a).2 ⟨p,hp,hf a⟩

/-- For generic G over W, the definability of the deciding sets in W gives the truth lemma. -/
theorem generic_truth {W : Set ZFSet.{u}} {w : P → ZFSet.{u}}
    (hW : ∀ {x y}, y ∈ W → x ∈ y → x ∈ W) (hG : GenericOver W w G)
    (ha : AtomicDefinability W w)
    (hi : ∀ {n} (φ ψ : setLanguage.BoundedFormula α n) (v : α → {a : Name P // a.code w ∈ W})
      (xs : Fin n → {a : Name P // a.code w ∈ W}),
      Extraction.InternalSets.subsetCode w (impDeciders φ ψ v xs) ∈ W)
    (hu : ∀ {n} (φ : setLanguage.BoundedFormula α (n+1)) (v : α → {a : Name P // a.code w ∈ W})
      (xs : Fin n → {a : Name P // a.code w ∈ W}),
      Extraction.InternalSets.subsetCode w (allDeciders φ v xs) ∈ W)
    {n} (φ : setLanguage.BoundedFormula α n) (v : α → {a : Name P // a.code w ∈ W})
    (xs : Fin n → {a : Name P // a.code w ∈ W}) :
    φ.Realize (interpret _ G ∘ v) (interpret _ G ∘ xs) ↔
      ∃ p ∈ G, Forces {a : Name P | a.code w ∈ W} φ v xs p :=
  realize_iff_forces (hereditaryNames_of_transitive W w hW) (hG.atomicGeneric ha.mem ha.eq)
    ⟨fun φ ψ v xs => hG.meets _ (hi φ ψ v xs) (impDeciders_dense φ ψ v xs),
     fun φ v xs => hG.meets _ (hu φ v xs) (allDeciders_dense φ v xs)⟩ φ v xs

omit [Preorder P] in
theorem interpretations_eq_extension (W : Set ZFSet.{u}) (w : P → ZFSet.{u}) (G : Set P) :
    interpretations {a : Name P | a.code w ∈ W} G = extension W w G := by
  ext x
  exact ⟨fun ⟨a,h⟩ => ⟨a.val,a.prop,h⟩,fun ⟨a,ha,h⟩ => ⟨⟨a,ha⟩,h⟩⟩

end Forcing.SetFormula
