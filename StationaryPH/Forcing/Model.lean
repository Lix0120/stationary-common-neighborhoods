import StationaryPH.Forcing.SetFormulas

namespace Forcing.SetFormula
open Set FirstOrder
universe u
variable {W : Set ZFSet.{u}}

/-- Separation with parameters for every formula in the language of membership. -/
structure Separation (W : Set ZFSet.{u}) : Prop where
  separate {α : Type} (φ : Fml (Unit ⊕ α)) (ρ : α → W) (a : W) :
    ∃ s : W, ∀ z : W, z.1 ∈ s.1 ↔ z.1 ∈ a.1 ∧ φ.Realize (Sum.elim (fun _ => z) ρ)

/-- Collection with the input as the first distinguished variable and the witness as the second. -/
structure Collection (W : Set ZFSet.{u}) : Prop where
  collect {α : Type} (φ : Fml (Unit ⊕ (Unit ⊕ α))) (ρ : α → W) (a : W)
    (total : ∀ x : W, x.1 ∈ a.1 → ∃ y : W,
      φ.Realize (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) ρ))) :
    ∃ b : W, ∀ x : W, x.1 ∈ a.1 → ∃ y : W, y.1 ∈ b.1 ∧
      φ.Realize (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) ρ))

/-- A transitive model of ZF without Power Set, with Collection. -/
structure ZFMinus (W : Set ZFSet.{u}) extends Separation W, Collection W : Prop where
  transitive : Transitive W
  empty_mem : ∅ ∈ W
  pair_mem {a b : ZFSet.{u}} : a ∈ W → b ∈ W → ({a,b} : ZFSet) ∈ W
  union_mem {a : ZFSet.{u}} : a ∈ W → ZFSet.sUnion a ∈ W
  infinity : ZFSet.omega ∈ W

/-- A transitive model of ZFC⁻ with Collection and ordinal enumerations. -/
structure ZFCMinus (W : Set ZFSet.{u}) extends ZFMinus W : Prop where
  wellOrder (a : W) : ∃ o : W, o.1.IsOrdinal ∧
    ∃ e : o.1.toSet ≃ a.1.toSet,
      Extraction.InternalSets.graph (fun x : o.1.toSet => x.1) (fun x => (e x).1) ∈ W

theorem Separation.sep_mem (h : Separation W) (hW : Transitive W)
    {α : Type} (φ : Fml (Unit ⊕ α)) (ρ : α → W) {a : ZFSet.{u}} (ha : a ∈ W)
    (p : ZFSet.{u} → Prop)
    (hp : ∀ x : W, x.1 ∈ a → (φ.Realize (Sum.elim (fun _ => x) ρ) ↔ p x.1)) :
    a.sep p ∈ W := by
  obtain ⟨s,hs⟩ := h.separate φ ρ ⟨a,ha⟩
  have he : s.1 = a.sep p := by
    apply ext_on (fun _ h => hW s.2 h) (fun _ h => hW ha (ZFSet.mem_sep.1 h).1)
    intro z
    rw [hs,ZFSet.mem_sep]
    exact and_congr_right (hp z)
  exact he ▸ s.2

/-- Existential quantification of the input over a set, with the witness variable free. -/
noncomputable def imageFormula {α : Type} (φ : Fml (Unit ⊕ (Unit ⊕ α))) : Fml (Unit ⊕ (Unit ⊕ α)) :=
  exIn (Sum.inr (Sum.inl ())) fun i t =>
    φ.relabel (Sum.elim (fun _ => t) (Sum.elim (fun _ => i (Sum.inl ())) (fun p => i (Sum.inr (Sum.inr p)))))

theorem realize_imageFormula {α : Type} (hW : Transitive W)
    (φ : Fml (Unit ⊕ (Unit ⊕ α))) (ρ : α → W) (a y : W) :
    (imageFormula φ).Realize (Sum.elim (fun _ => y) (Sum.elim (fun _ => a) ρ)) ↔
    ∃ x : W, x.1 ∈ a.1 ∧ φ.Realize (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) ρ)) := by
  rw [imageFormula,realize_exIn hW]
  simp only [Language.Formula.realize_relabel]
  have eqv (z : W) : (extend (Sum.elim (fun _ : Unit => y) (Sum.elim (fun _ : Unit => a) ρ)) z) ∘
      Sum.elim (fun _ : Unit => Sum.inr ()) (Sum.elim (fun _ : Unit => Sum.inl (Sum.inl ()))
        (fun p : α => Sum.inl (Sum.inr (Sum.inr p)))) =
      Sum.elim (fun _ => z) (Sum.elim (fun _ => y) ρ) := by
    funext t; rcases t with ⟨⟩ | (⟨⟩ | t) <;> rfl
  simp only [eqv,Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun ⟨z,hz,h⟩ => ⟨⟨z,hW a.2 hz⟩,hz,h⟩,fun ⟨z,hz,h⟩ => ⟨z.1,hz,h⟩⟩

/-- Collection in which every member of the collecting set is a witness. -/
theorem strong_collection {α : Type} (hW : Transitive W) (hs : Separation W) (hc : Collection W)
    (φ : Fml (Unit ⊕ (Unit ⊕ α))) (ρ : α → W) (a : W)
    (R : W → W → Prop) (he : ∀ x y, φ.Realize (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) ρ)) ↔ R x y)
    (ht : ∀ x : W, x.1 ∈ a.1 → ∃ y, R x y) :
    ∃ b : W, (∀ x : W, x.1 ∈ a.1 → ∃ y : W, y.1 ∈ b.1 ∧ R x y) ∧
      ∀ y : W, y.1 ∈ b.1 → ∃ x : W, x.1 ∈ a.1 ∧ R x y := by
  obtain ⟨b,hb⟩ := hc.collect φ ρ a (fun x hx => (ht x hx).imp (fun y h => (he x y).2 h))
  obtain ⟨c,hc⟩ := hs.separate (imageFormula φ) (Sum.elim (fun _ => a) ρ) b
  have hc' (y : W) : y.1 ∈ c.1 ↔ y.1 ∈ b.1 ∧ ∃ x : W, x.1 ∈ a.1 ∧ R x y := by
    rw [hc,realize_imageFormula hW]
    simp only [he]
  refine ⟨c,?_,fun y hy => ((hc' y).1 hy).2⟩
  intro x hx
  obtain ⟨y,hy,H⟩ := hb x hx
  have h := (he x y).1 H
  exact ⟨y,(hc' y).2 ⟨hy,x,hx,h⟩,h⟩

/-- Functional Replacement from Collection and Separation. -/
theorem replacement {α : Type} (hW : Transitive W) (hs : Separation W) (hc : Collection W)
    (φ : Fml (Unit ⊕ (Unit ⊕ α))) (ρ : α → W) (a : W) (f : a.1.toSet → W)
    (hf : ∀ (x : a.1.toSet) (y : W), φ.Realize (Sum.elim (fun _ => ⟨x.1,hW a.2 x.2⟩)
        (Sum.elim (fun _ => y) ρ)) ↔ y = f x) :
    ZFSet.range (fun x => (f x).1) ∈ W := by
  obtain ⟨b,hb⟩ := hc.collect φ ρ a (fun x hx => ⟨_,(hf ⟨x.1,hx⟩ _).2 rfl⟩)
  have hm := hs.sep_mem hW (imageFormula φ) (Sum.elim (fun _ => a) ρ) b.2
    (fun y => ∃ x, (f x).1 = y) (by
      intro y _
      rw [realize_imageFormula hW]
      exact ⟨fun ⟨x,hx,h⟩ => ⟨⟨x.1,hx⟩,congrArg Subtype.val ((hf _ y).1 h).symm⟩,
        fun ⟨x,he⟩ => ⟨⟨x.1,hW a.2 x.2⟩,x.2,(hf x y).2 (Subtype.ext he.symm)⟩⟩)
  have he : b.1.sep (fun y => ∃ x, (f x).1 = y) = ZFSet.range (fun x => (f x).1) := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_sep,ZFSet.mem_range]
    refine ⟨And.right,fun hz => ⟨?_,hz⟩⟩
    obtain ⟨x,rfl⟩ := hz
    obtain ⟨y,hy,hy'⟩ := hb ⟨x.1,hW a.2 x.2⟩ x.2
    simpa only [← (hf x y).1 hy'] using hy
  exact he ▸ hm

end Forcing.SetFormula
