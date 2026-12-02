import StationaryPH.InternalCodes

namespace Extraction.InternalSets

open Set Cardinal
universe u
noncomputable section

variable {K : Type u} {A : BooleanSubalgebra (Set K)} {W : Set ZFSet.{u}}

/-- Positivity, density, and countable closure for a family of elements of the algebra. -/
structure DenseInAlgebra (I : Order.Ideal A) (D : Set A) : Prop where
  pos : ∀ a ∈ D, a ∉ I
  dense : ∀ a : A, a ∉ I → ∃ d ∈ D, d ≤ a
  closed : ∀ f : ℕ → A, (∀ n, f n ∈ D) → (∀ n, f (n+1) ≤ f n) →
    ∃ d ∈ D, ∀ n, d ≤ f n

theorem DenseInAlgebra.denseOn {I : Order.Ideal A} [I.IsProper] {D : Set A}
    (h : DenseInAlgebra I D) :
    DenseOn (fun S => S ∈ A ∧ (coverIdeal I).Pos S) (Subtype.val '' D) := by
  constructor
  · rintro _ ⟨a,ha,rfl⟩
    exact ⟨a.2,fun e => h.pos a ha ((coverIdeal_null_iff I a).1 e)⟩
  · intro S hS
    let a : A := ⟨S,hS.1⟩
    obtain ⟨d,hd,hda⟩ := h.dense a (fun e => hS.2 ((coverIdeal_null_iff I a).2 e))
    exact ⟨d,⟨d,hd,rfl⟩,hda⟩
  · intro f hf hanti
    choose a ha he using hf
    obtain ⟨d,hd,hl⟩ := h.closed a ha (fun n => by
      change (a (n+1)).1 ⊆ (a n).1
      rw [he,he]
      exact hanti n)
    exact ⟨d,⟨d,hd,rfl⟩,fun n => he n ▸ hl n⟩

/-- The ideal hypotheses from Lemmas 5.3(1,2) used in Lemma 5.5. The internal
completeness hypothesis is only needed at ω. Internal sequences are set-theoretic
function graphs in the class. -/
structure LocalIdealProperties [LinearOrder K] (v : K → ZFSet.{u}) (W : Set ZFSet.{u})
    {A : BooleanSubalgebra (Set K)} (I : Order.Ideal A) : Prop where
  bounded : ∀ a : A, (∃ b : K, ∀ x ∈ a.1, x < b) → a ∈ I
  club : ∀ a : A, IsClub a.1 → aᶜ ∈ I
  countable : ∀ f : ℕ → A, graph natCode (fun n => subsetCode v (f n).1) ∈ W →
    (∀ n, f n ∈ I) → ∃ a ∈ I, a.1 = ⋃ n, (f n).1
  normal : ∀ f : K → A, graph v (fun x => subsetCode v (f x).1) ∈ W →
    (∀ x, f x ∈ I) → ∃ a ∈ I, a.1 = {y | ∃ x < y, y ∈ (f x).1}
  nullIndices : ∀ f : K → A, graph v (fun x => subsetCode v (f x).1) ∈ W →
    subsetCode v {x | f x ∈ I} ∈ W

/-- The internal subsets of κ are represented by their von Neumann ordinal codes. -/
abbrev subsets {κ : Cardinal.{u}} (hW : SeparationReplacement W)
    (hκ : subsetCode (ordinalValue (K := κ.ord.toType)) univ ∈ W) :
    BooleanSubalgebra (Set κ.ord.toType) := internalAlgebra hW.toSetOperations ordinalValue_injective hκ

/-- The extraction of Lemma 5.5 on actual internal subsets and actual internal
colorings, using Separation and Replacement for the stated set operations and
two bijections whose graphs are in the class. -/
theorem extraction_for_internal_sets {κ : Cardinal.{u}} (hreg : κ.IsRegular) (hu : ℵ₀ < κ)
    (hW : SeparationReplacement W)
    (hκ : subsetCode (ordinalValue (K := κ.ord.toType)) univ ∈ W) (hω : ClosedOmega W)
    (D : Coding W (ordinalValue (K := κ.ord.toType)))
    (I : Order.Ideal (subsets hW hκ)) [I.IsProper]
    (hI : LocalIdealProperties ordinalValue W I) (hd : ∃ d, DenseInAlgebra I d)
    (c : PairColoring κ.ord.toType) (hc : Coding.coloringGraph ordinalValue c ∈ W) :
    ∃ (i : ℕ) (X : subsets hW hκ), X ∉ I ∧
      ∀ F : Finset κ.ord.toType, ↑F ⊆ X.1 →
        ∃ Y : subsets hW hκ, Y.1 = gamma c i X.1 F ∧ Y ∉ I := by
  let v := ordinalValue (K := κ.ord.toType)
  have hv : Function.Injective v := ordinalValue_injective
  have hlt (x y : κ.ord.toType) : x < y ↔ v x ∈ v y := ordinalValue_mem.symm
  let T := D.internalCodes hW hv hκ hlt
  have rows (r : κ.ord.toType → κ.ord.toType → Prop)
      (hr : T.relation r ∈ subsets hW hκ) :
      graph v (fun a => subsetCode v {b | r a b}) ∈ W ∧
      ∀ a, {b | r a b} ∈ subsets hW hκ := by
    have hg := D.rowGraph_mem hW hv hκ hlt hr
    refine ⟨hg, fun a => ?_⟩
    have hi := hW.range_mem hg
    rw [graphRange_graph] at hi
    exact hW.transitive hi (ZFSet.mem_range.2 ⟨a,rfl⟩)
  have hN : NullIndices T (coverIdeal I) := by
    intro r hr
    obtain ⟨hg,hm⟩ := rows r hr
    let f (a : κ.ord.toType) : subsets hW hκ := ⟨{b | r a b},hm a⟩
    have H := hI.nullIndices f hg
    have eqn : {a | (coverIdeal I).Null {b | r a b}} = {a | f a ∈ I} := by
      ext a; exact coverIdeal_null_iff I (f a)
    rw [eqn]
    exact H
  have hn : InternallyNormal T (coverIdeal I) := by
    intro r hr hnull
    obtain ⟨hg,hm⟩ := rows r hr
    let f (a : κ.ord.toType) : subsets hW hκ := ⟨{b | r a b},hm a⟩
    obtain ⟨a,ha,he⟩ := hI.normal f hg (fun x => (coverIdeal_null_iff I (f x)).1 (hnull x))
    exact ⟨a,ha,he.ge⟩
  have hs (x : κ.ord.toType) : (coverIdeal I).Null {x} := by
    letI := Cardinal.noMaxOrder hu.le
    obtain ⟨b,hb⟩ := exists_gt x
    have hx : v x ∈ W := hW.transitive hκ (mem_subsetCode.2 ⟨x,trivial,rfl⟩)
    have hs : subsetCode v {x} = ({v x, v x} : ZFSet) := by
      apply ZFSet.ext
      simp [mem_subsetCode,eq_comm]
    have hsW : subsetCode v {x} ∈ W := hs.symm ▸ hW.pair_mem hx hx
    let a : subsets hW hκ := ⟨{x},hsW⟩
    exact ⟨a,hI.bounded a ⟨b,fun y hy => (Set.mem_singleton_iff.1 hy) ▸ hb⟩,Subset.rfl⟩
  obtain ⟨d,hd⟩ := hd
  exact extraction_on_subalgebra hreg hu T I (countablyCompleteOn_of_closedOmega
    hW.toSetOperations hv hκ hω I hI.countable) hN hn hs (fun C hC hi =>
      (coverIdeal_null_iff I ((⟨C,hC⟩ : subsets hW hκ)ᶜ)).2 (hI.club _ hi))
    ⟨_,hd.denseOn⟩ c (D.edges_mem hW hv hκ hlt c hc)

end
end Extraction.InternalSets
