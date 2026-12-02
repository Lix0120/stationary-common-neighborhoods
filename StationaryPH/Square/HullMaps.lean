import StationaryPH.Square.HullIntersection
import StationaryPH.Square.LeastWitness

namespace Square.Jensen.Hull
open Set FirstOrder Forcing Forcing.SetFormula
open Constructible (ordinal)
universe u
noncomputable section

private def rangeSet {S W : Set ZFSet.{u}} (j : S ↪ₑ[setLanguage] W) : Set ZFSet.{u} :=
  Set.range (fun x : S => (j x).1)

private def rangeIso {S W : Set ZFSet.{u}} (j : S ↪ₑ[setLanguage] W) : S ≃[setLanguage] rangeSet j where
  toEquiv := Equiv.ofInjective (fun x : S => (j x).1) (fun _ _ h => j.injective (Subtype.ext h))
  map_fun' := fun {_} f => nomatch f
  map_rel' := fun {_} R => by
    cases R; intro v
    change (j (v 0)).1 ∈ (j (v 1)).1 ↔ (v 0).1 ∈ (v 1).1
    exact (j.map_formula (isMem (0 : Fin 2) 1) v)

private theorem elementary_range {β : Ordinal.{u}} {S : Set ZFSet.{u}}
    (j : S ↪ₑ[setLanguage] (level β).toSet) : Elementary β (rangeSet j) := by
  let e := rangeIso j
  refine ⟨j.comp e.symm.toElementaryEmbedding,fun y => ?_⟩
  have eq := e.apply_symm_apply y
  exact congrArg (fun x : rangeSet j => x.1) eq

variable {β γ : Ordinal.{u}} (j : (level γ).toSet ↪ₑ[setLanguage] (level β).toSet)

def image (S : Set ZFSet.{u}) : Set ZFSet.{u} := {y | ∃ x : (level γ).toSet, x.1 ∈ S ∧ (j x).1 = y}

def preimage (Y : Set ZFSet.{u}) : Set ZFSet.{u} := {z | ∃ x : (level γ).toSet, x.1 = z ∧ (j x).1 ∈ Y}

theorem image_elementary {S : Set ZFSet.{u}} (el : Elementary γ S) : Elementary β (image j S) := by
  obtain ⟨e,inc⟩ := el
  have he : rangeSet (j.comp e) = image j S := by
    ext y
    exact ⟨fun ⟨x,h⟩ => ⟨e x,inc x ▸ x.2,h⟩,fun ⟨x,hx,he⟩ => ⟨⟨x.1,hx⟩,
      (congrArg (fun z => (j z).1) (show e ⟨x.1,hx⟩ = x from Subtype.ext (inc _))).trans he⟩⟩
  exact he ▸ elementary_range (j.comp e)

theorem mem_preimage {Y : Set ZFSet.{u}} (x : (level γ).toSet) : x.1 ∈ preimage j Y ↔ (j x).1 ∈ Y :=
  ⟨fun ⟨z,e,h⟩ => (show z = x from Subtype.ext e) ▸ h,fun h => ⟨x,rfl,h⟩⟩

private theorem map_extend {ι : Type} (p : ι → (level γ).toSet) (x : (level γ).toSet) :
    j ∘ extend p x = extend (j ∘ p) (j x) := by funext i; cases i <;> rfl

theorem preimage_elementary {Y : Set ZFSet.{u}} (el : Elementary β Y) : Elementary γ (preimage j Y) := by
  apply elementary_of_definablyClosed (preimage j Y) (fun _ ⟨x,e,_⟩ => e ▸ x.2)
  intro ι φ p hp x hx un
  have H := (j.map_formula φ (extend p x)).2 hx
  rw [map_extend] at H
  let χ : Fml (ι ⊕ Unit) := allSets fun l y =>
    (φ.relabel (Sum.elim (l ∘ Sum.inl) (fun _ => y))).imp (isEq y (l (Sum.inr ())))
  have rχ {W : Set ZFSet.{u}} (v : ι → W) (a : W) :
      χ.Realize (extend v a) ↔ ∀ z : W, φ.Realize (extend v z) → z = a := by
    simp only [χ,realize_allSets,Language.Formula.realize_imp,Language.Formula.realize_relabel,realize_isEq]
    have e (z : W) : extend (extend v a) z ∘ Sum.elim (Sum.inl ∘ Sum.inl) (fun _ : Unit => Sum.inr ()) = extend v z := by
      funext i; cases i <;> rfl
    simp only [e,extend,Sum.elim_inl,Sum.elim_inr,Subtype.ext_iff]
  have U := (j.map_formula χ (extend p x)).2 ((rχ p x).2 un)
  rw [map_extend] at U
  apply (mem_preimage j x).2
  exact el.definablyClosed φ (j ∘ p) (fun i => (mem_preimage j _).1 (hp i)) (j x) H ((rχ _ _).1 U)

/-- The two ordinal clauses of an inverse collapse. -/
structure MapsOrdinal (δ α : Ordinal.{u}) : Prop where
  below : δ < γ
  fixes : ∀ η (h : η < δ), (j (mark (h.trans below))).1 = ordinal η
  sends : (j (mark below)).1 = ordinal α

theorem MapsOrdinal.mem_image_ordinal {δ α : Ordinal.{u}} (m : MapsOrdinal j δ α) (S : Set ZFSet.{u})
    {η : Ordinal.{u}} (hη : η < α) : ordinal η ∈ image j S ↔ η < δ ∧ ordinal η ∈ S := by
  constructor
  · rintro ⟨x,hx,ex⟩
    let d := mark m.below
    have hy : (j x).1 ∈ (j d).1 := ex.symm ▸ m.sends.symm ▸ Constructible.mem_ordinal.2 ⟨η,hη,rfl⟩
    have hmem : x.1 ∈ ordinal δ := (j.map_formula (isMem (0 : Fin 2) 1) ![x,d]).1 hy
    obtain ⟨ξ,hξ,he⟩ := Constructible.mem_ordinal.1 hmem
    have eq : mark (hξ.trans m.below) = x := Subtype.ext he
    have e : ordinal ξ = ordinal η := (m.fixes ξ hξ).symm.trans ((congrArg (fun z => (j z).1) eq).trans ex)
    have e' : ξ = η := by simpa only [Constructible.rank_ordinal] using congrArg ZFSet.rank e
    exact ⟨e' ▸ hξ,e ▸ he.symm ▸ hx⟩
  · rintro ⟨h,hs⟩
    exact ⟨mark (h.trans m.below),hs,m.fixes _ h⟩

theorem MapsOrdinal.image_initial {δ α : Ordinal.{u}} (m : MapsOrdinal j δ α) {S : Set ZFSet.{u}}
    (hi : Initial δ S) : Initial α (image j S) := by
  intro η hη h ξ hξ
  obtain ⟨lt,mem⟩ := (m.mem_image_ordinal j S hη).1 h
  exact (m.mem_image_ordinal j S (hξ.trans hη)).2 ⟨hξ.trans lt,hi η lt mem ξ hξ⟩

theorem MapsOrdinal.le {δ α : Ordinal.{u}} (m : MapsOrdinal j δ α) : δ ≤ α := by
  apply le_of_forall_lt
  intro ξ hξ
  let a := mark (hξ.trans m.below)
  have h : (j a).1 ∈ (j (mark m.below)).1 := (j.map_formula (isMem (0 : Fin 2) 1) ![a,mark m.below]).2
    (Constructible.mem_ordinal.2 ⟨ξ,hξ,rfl⟩)
  have eq : (j a).1 = ordinal ξ := m.fixes ξ hξ
  rw [eq,m.sends] at h
  simpa only [Constructible.rank_ordinal] using ZFSet.rank_lt_of_mem h

theorem MapsOrdinal.preimage_initial {δ α : Ordinal.{u}} (m : MapsOrdinal j δ α) {Y : Set ZFSet.{u}}
    (hi : Initial α Y) : Initial δ (preimage j Y) := by
  have eq (η) (hη : η < δ) : ordinal η ∈ preimage j Y ↔ ordinal η ∈ Y := by
    have e := mem_preimage j (Y := Y) (mark (hη.trans m.below))
    rw [m.fixes η hη] at e
    exact e
  intro η hη h ξ hξ
  exact (eq ξ (hξ.trans hη)).2 (hi η (hη.trans_le (m.le j)) ((eq η hη).1 h) ξ hξ)

/-- Least hulls commute with inverse collapse at the ordinal carried to α. -/
theorem MapsOrdinal.image_hull {δ α : Ordinal.{u}} (m : MapsOrdinal j δ α) (S : Set ZFSet.{u})
    (hS : S ⊆ (level γ).toSet) : image j (hull γ δ S) = hull β α (image j S) := by
  let Y := hull β α (image j S)
  have hI : image j S ⊆ (level β).toSet := fun _ ⟨x,_,e⟩ => e ▸ (j x).2
  have small : S ⊆ preimage j Y := fun z hz => ⟨⟨z,hS hz⟩,rfl,
    subset_hull α hI (show (j ⟨z,hS hz⟩).1 ∈ image j S from ⟨⟨z,hS hz⟩,hz,rfl⟩)⟩
  have sub := hull_least (preimage_elementary j (hull_elementary β α (image j S))) small
    (m.preimage_initial j (hull_initial β α (image j S)))
  refine Set.Subset.antisymm (fun _ ⟨x,hx,e⟩ => e ▸ (mem_preimage j x).1 (sub hx)) ?_
  apply hull_least (image_elementary j (hull_elementary γ δ S)) _ (m.image_initial j (hull_initial γ δ S))
  exact fun _ ⟨x,hx,e⟩ => ⟨x,subset_hull δ hS hx,e⟩

end
end Square.Jensen.Hull
