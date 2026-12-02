import StationaryPH.Square.WitnessStage
import StationaryPH.Square.JensenHull

namespace Square.Jensen
open Set FirstOrder Forcing Forcing.SetFormula
open Constructible (ordinal)
universe u
noncomputable section

/-- The least witness to membership in Q' is the height of the elementary
collapse (Jensen, Lemma 6.4). -/
theorem least_witness_collapse_range {α β δ : Ordinal.{u}} (le : δ ≤ α)
    (S : Set ZFSet.{u}) (e : S ↪ₑ[setLanguage] (level β).toSet) (incl : ∀ x, (e x).1 = x.1)
    (initial : ∀ γ < α, ordinal γ ∈ S ↔ γ < δ) (aS : ordinal α ∈ S)
    (φ : predicateLanguage.Sentence) (B : ZFSet.{u}) (bS : B ∩ ordinal α ∈ S)
    (w : Witness φ (B ∩ ordinal α) α β) (least : ¬ ∃ η < β, Witness φ (B ∩ ordinal α) α η) :
    ∃ η : Ordinal.{u}, ∃ w' : Witness φ (B ∩ ordinal δ) δ η, (¬ ∃ ξ < η, Witness φ (B ∩ ordinal δ) δ ξ) ∧
      ∃ j : (level η).toSet ↪ₑ[setLanguage] (level β).toSet,
        (∀ y : S, ∃ z : (level η).toSet, (j z).1 = y.1) ∧
        (∀ x : (level η).toSet, ∃ y : S, (j x).1 = y.1 ∧ x.1 = Hull.collapse S y.1) ∧
        (∀ γ (h : γ < δ), (j (mark (h.trans w'.1))).1 = ordinal γ) ∧
        (j (mark w'.1)).1 = ordinal α ∧ (j ⟨B ∩ ordinal δ,w'.2.1⟩).1 = B ∩ ordinal α := by
  obtain ⟨η,j,has,onto⟩ := Hull.uncollapse S e incl
  let a : S := ⟨ordinal α,aS⟩
  let b : S := ⟨B ∩ ordinal α,bS⟩
  obtain ⟨a',ea,ja⟩ := has a
  obtain ⟨b',eb,jb⟩ := has b
  have ha : a'.1 = ordinal δ := ea.trans (Hull.collapse_ordinal S le initial)
  have hb : b'.1 = B ∩ ordinal δ := eb.trans (Hull.collapse_inter_ordinal S le initial B)
  have hja : (j a').1 = ordinal α := (congrArg Subtype.val ja).trans (incl a)
  have hjb : (j b').1 = B ∩ ordinal α := (congrArg Subtype.val jb).trans (incl b)
  have H := least_witness_map_iff j a' b' ha hja φ
  rw [hb,hjb] at H
  obtain ⟨w',hmin⟩ := H.1 ⟨w,least⟩
  refine ⟨η,w',hmin,j,?_,?_,?_,?_,?_⟩
  · intro y
    obtain ⟨z,_,hz⟩ := has y
    exact ⟨z,(congrArg Subtype.val hz).trans (incl _)⟩
  · intro x
    obtain ⟨y,hy⟩ := onto x
    obtain ⟨z,hz,he⟩ := has y
    exact ⟨y,(congrArg Subtype.val hy).trans (incl y),
      (congrArg Subtype.val (j.injective (hy.trans he.symm))).trans hz⟩
  · intro γ hγ
    let z : S := ⟨ordinal γ,(initial γ (hγ.trans_le le)).2 hγ⟩
    obtain ⟨z',h',hz⟩ := has z
    have ez : z'.1 = ordinal γ := h'.trans (Hull.collapse_ordinal_of_all S (fun i hi => (initial i ((hi.trans hγ).trans_le le)).2 (hi.trans hγ)))
    have eq : mark (hγ.trans w'.1) = z' := Subtype.ext ez.symm
    rw [eq,hz,incl]
  · exact (show mark w'.1 = a' from Subtype.ext ha.symm) ▸ hja
  · exact (show (⟨B ∩ ordinal δ,w'.2.1⟩ : (level η).toSet) = b' from Subtype.ext hb.symm) ▸ hjb

theorem least_witness_collapse {α β δ : Ordinal.{u}} (le : δ ≤ α)
    (S : Set ZFSet.{u}) (e : S ↪ₑ[setLanguage] (level β).toSet) (incl : ∀ x, (e x).1 = x.1)
    (initial : ∀ γ < α, ordinal γ ∈ S ↔ γ < δ) (aS : ordinal α ∈ S)
    (φ : predicateLanguage.Sentence) (B : ZFSet.{u}) (bS : B ∩ ordinal α ∈ S)
    (w : Witness φ (B ∩ ordinal α) α β) (least : ¬ ∃ η < β, Witness φ (B ∩ ordinal α) α η) :
    ∃ η : Ordinal.{u}, ∃ w' : Witness φ (B ∩ ordinal δ) δ η, (¬ ∃ ξ < η, Witness φ (B ∩ ordinal δ) δ ξ) ∧
      ∃ j : (level η).toSet ↪ₑ[setLanguage] (level β).toSet,
        (∀ x : (level η).toSet, ∃ y : S, (j x).1 = y.1 ∧ x.1 = Hull.collapse S y.1) ∧
        (∀ γ (h : γ < δ), (j (mark (h.trans w'.1))).1 = ordinal γ) ∧
        (j (mark w'.1)).1 = ordinal α ∧ (j ⟨B ∩ ordinal δ,w'.2.1⟩).1 = B ∩ ordinal α := by
  obtain ⟨η,w',min,j,_,range,fix,a,b⟩ := least_witness_collapse_range le S e incl initial aS φ B bS w least
  exact ⟨η,w',min,j,range,fix,a,b⟩

end
end Square.Jensen
