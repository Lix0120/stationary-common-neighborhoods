import StationaryPH.Stationary
import Mathlib.Combinatorics.SimpleGraph.Path

namespace Extraction

open Set Cardinal
open scoped Ordinal
universe u v
variable {κ : Cardinal.{u}}

/-- The increasing enumeration of a subset of κ of cardinality κ. -/
noncomputable def increasingEnumeration {X : Set κ.ord.toType} (hX : #X = κ) :
    κ.ord.toType ≃o X := by
  have h : typeLT κ.ord.toType = typeLT X := by
    apply le_antisymm
    · calc
        typeLT κ.ord.toType = κ.ord := Ordinal.type_toType _
        _ = (#X).ord := congrArg Cardinal.ord hX.symm
        _ ≤ typeLT X := Cardinal.ord_le_type _
    · let e : ((· < ·) : X → X → Prop) ↪r ((· < ·) : κ.ord.toType → κ.ord.toType → Prop) :=
        { toEmbedding := Function.Embedding.subtype _, map_rel_iff' := Iff.rfl }
      exact e.ordinal_type_le
  exact OrderIso.ofRelIsoLT (Classical.choice (Ordinal.type_eq.mp h))

/-- The increasing enumeration maps each member of the ideal to a member of the ambient ideal. -/
theorem image_enumeration_null {I : Ideal κ.ord.toType} (hκ : κ.IsRegular) (hu : ℵ₀ < κ)
    (hNS : ∀ S, ¬ Stationary S → I.Null S) {X : Set κ.ord.toType} (hX : #X = κ)
    {A : Set κ.ord.toType} (hA : I.Null A) :
    I.Null ((fun a => (increasingEnumeration hX a).1) '' A) := by
  let e (a : κ.ord.toType) := (increasingEnumeration hX a).1
  have hm : StrictMono e := fun _ _ h => (increasingEnumeration hX).strictMono h
  let C := closurePoints e
  have hC : IsClub C := isClub_closurePoints hκ hu e
  have hN : I.Null Cᶜ := hNS _ fun h => by
    obtain ⟨_, hnot, hmem⟩ := h _ hC
    exact hnot hmem
  apply I.subset _ (I.union hA hN)
  rintro y ⟨a, ha, rfl⟩
  by_cases he : e a = a
  · left; simpa only [show (increasingEnumeration hX a).1 = a from he] using ha
  · right
    intro h
    exact (lt_irrefl (e a)) (h a (lt_of_le_of_ne hm.le_apply (Ne.symm he)))

/-- The color-i graph on the vertices in X. -/
def colorGraph {α : Type u} {L : Type v} (c : PairColoring α L) (i : L) (X : Set α) :
    SimpleGraph X where
  Adj x y := y.1 ∈ neighbors c i x.1
  symm x y := (neighbors_comm c i x.1 y.1).mp
  loopless _ h := h.choose rfl

/-- An I-indexed deletion is the image of a member of I under the increasing enumeration.
The remaining graph has a path of length at most n between every pair of vertices. -/
def DiameterAfterDeletions {L : Type v} (I : Ideal κ.ord.toType)
    (c : PairColoring κ.ord.toType L) (i : L) (X : Set κ.ord.toType) (n : ℕ) : Prop :=
  ∃ hX : #X = κ, ∀ A, I.Null A →
    let Z := (fun a => (increasingEnumeration hX a).1) '' A
    #(X \ Z : Set κ.ord.toType) = κ ∧ ∀ x y : ↥(X \ Z), ∃ p : (colorGraph c i (X \ Z)).Path x y, p.val.length ≤ n

private theorem outside_null {α : Type u} {I : Ideal α} {S Z : Set α}
    (hS : I.Pos S) (hZ : I.Null Z) : ∃ x ∈ S, x ∉ Z :=
  Set.not_subset.mp (fun h => hS (I.subset h hZ))

private theorem colorPath_two {α : Type u} {L : Type v} {c : PairColoring α L}
    {i : L} {X : Set α} (x y z : X) (hxz : z.1 ∈ neighbors c i x.1)
    (hyz : z.1 ∈ neighbors c i y.1) :
    ∃ p : (colorGraph c i X).Path x y, p.val.length ≤ 2 := by
  classical
  let w : (colorGraph c i X).Walk x y := .cons (v := z) hxz
    (.cons ((neighbors_comm c i y.1 z.1).mp hyz) .nil)
  exact ⟨w.toPath, w.length_bypass_le.trans (by rfl)⟩

/-- Proposition 2.1. Positive finite common neighborhoods give diameter at most two. -/
theorem diameter_two {I : Ideal κ.ord.toType} (hκ : κ.IsRegular) (hu : ℵ₀ < κ)
    (hNS : ∀ S, ¬ Stationary S → I.Null S) {L : Type v} {c : PairColoring κ.ord.toType L}
    {i : L} {X : Set κ.ord.toType}
    (h : ∀ F : Finset κ.ord.toType, ↑F ⊆ X → I.Pos (gamma c i X F)) :
    DiameterAfterDeletions I c i X 2 := by
  classical
  have hX : I.Pos X := by simpa using h ∅ (by simp)
  have hstat : Stationary X := by
    by_contra h'
    exact hX (hNS _ h')
  let hcard := hstat.cardinal hκ hu
  refine ⟨hcard, fun A hA => ?_⟩
  let Z := (fun a => (increasingEnumeration hcard a).1) '' A
  have hZ : I.Null Z := image_enumeration_null hκ hu hNS hcard hA
  dsimp only
  constructor
  · apply Stationary.cardinal _ hκ hu
    by_contra hn
    exact hX (I.subset (subset_diff_union X Z) (I.union (hNS _ hn) hZ))
  intro x y
  let F : Finset κ.ord.toType := {x.1,y.1}
  have hF : (↑F : Set κ.ord.toType) ⊆ X := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact x.2.1
    · exact Finset.mem_singleton.mp ha ▸ y.2.1
  obtain ⟨z, hz, hzZ⟩ := outside_null (h F hF) hZ
  exact colorPath_two x y ⟨z, hz.1, hzZ⟩ (hz.2 _ (by simp [F])) (hz.2 _ (by simp [F]))

private theorem stationary_diff {S Z : Set κ.ord.toType} (hκ : κ.IsRegular) (hu : ℵ₀ < κ)
    (hS : Stationary S) (hZ : ¬ Stationary Z) : Stationary (S \ Z) := by
  classical
  by_contra hn
  let I := nonstationaryIdeal hκ hu
  have h : I.Null S := I.subset (subset_diff_union _ _) (I.union hn hZ)
  exact h hS

set_option maxHeartbeats 800000 in
/-- Proposition 2.2. The stationary pattern (1.1) gives diameter at most four. -/
theorem diameter_four (hκ : κ.IsRegular) (hu : ℵ₀ < κ) {L : Type v}
    {c : PairColoring κ.ord.toType L} {i : L} {B : Set κ.ord.toType}
    (h : StationaryPattern c i B) : DiameterAfterDeletions (nonstationaryIdeal hκ hu) c i B 4 := by
  classical
  have hB : Stationary B := by
    simpa using h ∅ (empty_subset B) (by simpa using (aleph0_pos.trans hu))
  let hcard := hB.cardinal hκ hu
  refine ⟨hcard, fun A hA => ?_⟩
  let Z := (fun a => (increasingEnumeration hcard a).1) '' A
  have hZ : ¬ Stationary Z :=
    image_enumeration_null (I := nonstationaryIdeal hκ hu) hκ hu (fun _ hn => hn) hcard hA
  dsimp only
  refine ⟨(stationary_diff hκ hu hB hZ).cardinal hκ hu, ?_⟩
  intro x y
  let F : Set κ.ord.toType := {x.1,y.1}
  have hFB : F ⊆ B := by
    intro a ha
    rcases ha with rfl | ha
    · exact x.2.1
    · exact Set.mem_singleton_iff.mp ha ▸ y.2.1
  have hFin : #F < κ := by
    haveI : Finite F := ((Set.finite_singleton y.1).insert x.1).to_subtype
    exact mk_lt_aleph0.trans hu
  obtain ⟨z, ⟨⟨hz, hzxy⟩, hzZ⟩, _⟩ := (stationary_diff hκ hu (h F hFB hFin) hZ).unbounded hu (max x.1 y.1)
  obtain ⟨u, ⟨hu', huZ⟩, _⟩ := (stationary_diff hκ hu (hzxy x.1 (by simp [F])) hZ).unbounded hu z
  obtain ⟨v, ⟨hv, hvZ⟩, _⟩ := (stationary_diff hκ hu (hzxy y.1 (by simp [F])) hZ).unbounded hu u
  let z' : ↥(B \ Z) := ⟨z, hz, hzZ⟩
  let u' : ↥(B \ Z) := ⟨u, hu'.1, huZ⟩
  let v' : ↥(B \ Z) := ⟨v, hv.1, hvZ⟩
  let w : (colorGraph c i (B \ Z)).Walk x y :=
    .cons (v := u') (hu'.2 x.1 (by simp))
      (.cons (v := z') ((neighbors_comm c i z u).mp (hu'.2 _ (by simp)))
        (.cons (v := v') (hv.2 z (by simp))
          (.cons ((neighbors_comm c i y.1 v).mp (hv.2 y.1 (by simp))) .nil)))
  exact ⟨w.toPath, w.length_bypass_le.trans (by rfl)⟩

end Extraction
