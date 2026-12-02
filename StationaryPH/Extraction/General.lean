import StationaryPH.Extraction.Cardinal
import StationaryPH.Extraction.Frequent
import StationaryPH.Extraction.Good
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Preimage

namespace Extraction

open Set Cardinal
open scoped Cardinal

universe u v

/-- The recursion of Theorem 4.1. At stage `t`, the required indices are
the members of `h t` below `t`. -/
private theorem exists_sequence {J V : Type u} [LinearOrder J] [WellFoundedLT J]
    [DecidableEq V] (G : Finset V → Prop) (h₀ : G ∅) (r : V → V → Prop)
    (A : Set V) (h : J → Finset J)
    (step : ∀ (t : J) (v : Iio t → V) (F : Finset V), ∃ z : V,
      z ∈ A ∧ z ∉ range v ∧
      (∀ H : Finset V, ↑H ⊆ range v → G H → G (insert z H)) ∧
      (G F → ∀ y ∈ F, r y z)) :
    ∃ x : J → V, range x ⊆ A ∧ Function.Injective x ∧ ∀ (t : J), (∀ j ∈ h t, j < t) →
      ∀ j ∈ h t, r (x j) (x t) := by
  classical
  let F (t : J) (v : Iio t → V) := ((h t).subtype (· < t)).image v
  let x : J → V := wellFounded_lt.fix fun t prev =>
    let v (j : Iio t) := prev j.1 j.2
    (step t v (F t v)).choose
  have hx (t : J) :
      let v (j : Iio t) := x j.1
      x t ∈ A ∧ x t ∉ range v ∧
        (∀ H : Finset V, ↑H ⊆ range v → G H → G (insert (x t) H)) ∧
        (G (F t v) → ∀ y ∈ F t v, r y (x t)) := by
    dsimp only
    have eqn : x t = (step t (fun j : Iio t => x j.1)
        (F t (fun j : Iio t => x j.1))).choose := WellFounded.fix_eq _ _ _
    rw [eqn]
    exact (step t _ _).choose_spec
  have hne {j t : J} (hjt : j < t) : x j ≠ x t :=
    fun e => (hx t).2.1 ⟨⟨j, hjt⟩, e⟩
  refine ⟨x, fun _ ⟨t, ht⟩ => ht ▸ (hx t).1, fun j t e => le_antisymm (le_of_not_gt (fun H => hne H e.symm))
      (le_of_not_gt (fun H => hne H e)), ?_⟩
  have good (b : Finset J) : G (b.image x) := by
    induction b using Finset.induction_on_max with
    | h0 => simpa using h₀
    | step t b hlt ih =>
      rw [Finset.image_insert]
      refine (hx t).2.2.1 _ ?_ ih
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨⟨j, hlt j hj⟩, rfl⟩
  intro t ht
  have hF : F t (fun j : Iio t => x j.1) = (h t).image x := by
    ext y
    constructor
    · intro hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨j.1, Finset.mem_subtype.mp hj, rfl⟩
    · intro hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨⟨j, ht j hj⟩, Finset.mem_subtype.mpr hj, rfl⟩
  have edges := (hx t).2.2.2
  rw [hF] at edges
  exact fun j hj => edges (good _) _ (Finset.mem_image_of_mem _ hj)

open Classical in
/-- Choose a neighbor outside the earlier vertices and all their exceptional sets. -/
private theorem exists_extension {V : Type u} {κ : Cardinal.{u}}
    {I : Ideal V} {C : Type v} {c : PairColoring V C} {i : C} {B : ℕ → Set V}
    (hc : I.Complete κ) (hE : ∀ H, I.Null (exceptional I c i B H))
    (Y : Set V) (hY : I.Null Y) (hcard : #(Finset Y) < κ)
    (F : Finset V) (hF : Good I c i B F) :
    ∃ z ∈ ⋃ n, B n, z ∉ Y ∧
      (∀ H : Finset V, ↑H ⊆ Y → Good I c i B H → Good I c i B (insert z H)) ∧
      ∀ y ∈ F, z ∈ neighbors c i y := by
  classical
  let E (H : Finset Y) := exceptional I c i B (H.map (Function.Embedding.subtype _))
  have hN := I.union hY (hc (Finset Y) hcard E (fun _ => hE _))
  obtain ⟨m, hm⟩ := hF
  have hpos := hm m le_rfl
  obtain ⟨z, hz, he⟩ := Set.not_subset.mp (fun h => hpos (I.subset h hN))
  have hzB : z ∈ ⋃ n, B n := mem_iUnion.mpr ⟨m, hz.1⟩
  refine ⟨z, hzB, fun hy => he (Or.inl hy), ?_, hz.2⟩
  intro H hHY hH
  by_contra hbad
  apply he
  apply Or.inr
  apply mem_iUnion.mpr
  refine ⟨H.subtype (· ∈ Y), ?_⟩
  dsimp only [E]
  rw [Finset.subtype_map_of_mem (fun _ hy => hHY hy)]
  exact ⟨hzB, hH, hbad⟩

/-- Each finite set of indices has κ later requests. The corresponding distinct
vertices are common neighbors of its image. -/
private theorem card_gamma_range {κ : Cardinal.{u}} {V : Type u}
    {C : Type v} {c : PairColoring V C} {i : C} (hV : #V = κ)
    (h : κ.ord.toType → Finset κ.ord.toType)
    (hcard : ∀ a, #{t // h t = a ∧ ∀ j ∈ a, j < t} = κ)
    {x : κ.ord.toType → V} (hx : Function.Injective x)
    (hedge : ∀ t, (∀ j ∈ h t, j < t) → ∀ j ∈ h t, x t ∈ neighbors c i (x j))
    (F : Finset V) (hF : ↑F ⊆ range x) : #(gamma c i (range x) F) = κ := by
  classical
  let a := F.preimage x hx.injOn
  have ha : a.image x = F := by
    dsimp only [a]
    rw [Finset.image_preimage]
    exact Finset.filter_true_of_mem (fun y hy => hF hy)
  let f : {t // h t = a ∧ ∀ j ∈ a, j < t} → gamma c i (range x) F := fun t =>
    ⟨x t.1, ⟨t.1, rfl⟩, by
      intro y hy
      rw [← ha] at hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      exact hedge t.1 (t.2.1.symm ▸ t.2.2) j (t.2.1.symm ▸ hj)⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (hx (congrArg Subtype.val he))
  refine le_antisymm ((mk_set_le _).trans hV.le) ?_
  exact (hcard a).ge.trans (mk_le_of_injective hf)

/-- Theorem 4.1, general case, after the choice of a frequent sequence. -/
theorem extract_of_frequentSeq {κ : Cardinal.{u}} (hu : ℵ₀ < κ)
    {I : Ideal κ.ord.toType} (hI : I.Uniform κ) (hc : I.Complete κ)
    {C : Type v} {c : PairColoring κ.ord.toType C} {i : C} {B : ℕ → Set κ.ord.toType}
    (hB : FrequentSeq I c i B) :
    ∃ X ⊆ ⋃ n, B n, ∀ F : Finset κ.ord.toType, ↑F ⊆ X → #(gamma c i X F) = κ := by
  classical
  letI : DecidableEq κ.ord.toType := Classical.decEq _
  obtain ⟨h, hs⟩ := exists_schedule hu
  obtain ⟨x, hsub, hx, hedge⟩ := exists_sequence (Good I c i B) (good_empty hB)
    (fun y z => z ∈ neighbors c i y) (⋃ n, B n) h (by
      intro t v F
      have hY : #(range v) < κ := mk_range_le.trans_lt (mk_Iio_ord_toType t)
      let F' := if Good I c i B F then F else ∅
      have hg : Good I c i B F' := by
        by_cases hf : Good I c i B F
        · simp [F', hf]
        · simpa [F', hf] using good_empty hB
      obtain ⟨z, hz, hnew, hext, hN⟩ := exists_extension hc
        (exceptional_null (countablyComplete_of_complete hu hc) hB)
        (range v) (hI _ hY) (mk_finset_lt hu hY) F' hg
      exact ⟨z, hz, hnew, hext, fun hf y hy => hN y (by simpa [F', hf] using hy)⟩)
  exact ⟨range x, hsub, card_gamma_range (mk_ord_toType κ) h hs hx hedge⟩

/-- Theorem 4.1. Every finite subset of `X` has κ common neighbors in `X`
in the same color, including the empty subset. -/
theorem common_neighbors {κ : Cardinal.{u}} (hu : ℵ₀ < κ)
    {I : Ideal κ.ord.toType} (hI : I.Uniform κ) (hc : I.Complete κ)
    (hd : I.ClosedDense) (c : PairColoring κ.ord.toType) :
    ∃ (i : ℕ) (X : Set κ.ord.toType),
      ∀ F : Finset κ.ord.toType, ↑F ⊆ X → #(gamma c i X F) = κ := by
  obtain ⟨i, B, hB⟩ := exists_frequentSeq (countablyComplete_of_complete hu hc)
    (singleton_null_of_uniform hu hI) hd c
  obtain ⟨X, _, hX⟩ := extract_of_frequentSeq hu hI hc hB
  exact ⟨i, X, hX⟩

end Extraction
