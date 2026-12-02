import StationaryPH.LocalIdeal
import Mathlib.SetTheory.ZFC.Ordinal

namespace Extraction.InternalSets

open Set Cardinal
universe u
variable {K : Type u}

noncomputable section

/-- The von Neumann ordinal corresponding to a point of a well-order. -/
def ordinalValue [LinearOrder K] [WellFoundedLT K] (a : K) : ZFSet.{u} :=
  wellFounded_lt.fix (fun b f => ZFSet.range (fun x : Iio b => f x.1 x.2)) a

theorem mem_ordinalValue_iff [LinearOrder K] [WellFoundedLT K] {a : K} {z : ZFSet.{u}} :
    z ∈ ordinalValue a ↔ ∃ b < a, ordinalValue b = z := by
  rw [ordinalValue, WellFounded.fix_eq]
  change z ∈ ZFSet.range (fun b : Iio a => ordinalValue b.1) ↔ _
  simp [ZFSet.mem_range]

theorem ordinalValue_mem_of_lt [LinearOrder K] [WellFoundedLT K] {a b : K} (h : a < b) :
    ordinalValue a ∈ ordinalValue b := mem_ordinalValue_iff.2 ⟨a,h,rfl⟩

theorem ordinalValue_injective [LinearOrder K] [WellFoundedLT K] :
    Function.Injective (ordinalValue (K := K)) := by
  intro a b h
  rcases lt_trichotomy a b with H | H | H
  · exact (ZFSet.mem_irrefl _ (h ▸ ordinalValue_mem_of_lt H)).elim
  · exact H
  · exact (ZFSet.mem_irrefl _ (h.symm ▸ ordinalValue_mem_of_lt H)).elim

@[simp] theorem ordinalValue_mem [LinearOrder K] [WellFoundedLT K] {a b : K} :
    ordinalValue a ∈ ordinalValue b ↔ a < b := by
  refine ⟨?_, ordinalValue_mem_of_lt⟩
  rintro h
  obtain ⟨x, hx, he⟩ := mem_ordinalValue_iff.1 h
  exact ordinalValue_injective he ▸ hx

/-- A subset of the coded domain as a ZFC set. -/
def subsetCode (v : K → ZFSet.{u}) (S : Set K) : ZFSet.{u} :=
  ZFSet.range fun x : S => v x

@[simp] theorem mem_subsetCode {v : K → ZFSet.{u}} {S : Set K} {z : ZFSet.{u}} :
    z ∈ subsetCode v S ↔ ∃ a ∈ S, v a = z := by simp [subsetCode, ZFSet.mem_range]

@[simp] theorem val_mem_subsetCode {v : K → ZFSet.{u}} (hv : Function.Injective v)
    {S : Set K} {a : K} : v a ∈ subsetCode v S ↔ a ∈ S := by
  rw [mem_subsetCode]
  exact ⟨fun ⟨_,hx,he⟩ => hv he ▸ hx, fun h => ⟨_,h,rfl⟩⟩

theorem carrier_isOrdinal [LinearOrder K] [WellFoundedLT K] :
    (subsetCode (ordinalValue (K := K)) univ).IsOrdinal := by
  constructor
  · intro x hx y hy
    obtain ⟨b,_,rfl⟩ := mem_subsetCode.1 hx
    obtain ⟨a,_,rfl⟩ := mem_ordinalValue_iff.1 hy
    exact mem_subsetCode.2 ⟨_, trivial,rfl⟩
  · intro x y z hxy hyz hz
    obtain ⟨c,_,rfl⟩ := mem_subsetCode.1 hz
    obtain ⟨b,hb,rfl⟩ := mem_ordinalValue_iff.1 hyz
    obtain ⟨a,ha,rfl⟩ := mem_ordinalValue_iff.1 hxy
    exact ordinalValue_mem_of_lt (ha.trans hb)

@[simp] theorem subsetCode_empty (v : K → ZFSet.{u}) : subsetCode v ∅ = ∅ := by
  apply ZFSet.ext
  simp

theorem subsetCode_union (v : K → ZFSet.{u}) (S T : Set K) :
    subsetCode v (S ∪ T) = subsetCode v S ∪ subsetCode v T := by
  apply ZFSet.ext
  simp only [mem_subsetCode, mem_union, ZFSet.mem_union]
  aesop

theorem subsetCode_diff {v : K → ZFSet.{u}} (hv : Function.Injective v) (S T : Set K) :
    subsetCode v (S \ T) = subsetCode v S \ subsetCode v T := by
  apply ZFSet.ext
  intro z
  simp only [mem_subsetCode, mem_diff, ZFSet.mem_diff]
  constructor
  · rintro ⟨a,⟨ha,ha'⟩,rfl⟩
    exact ⟨⟨a,ha,rfl⟩, fun ⟨b,hb,he⟩ => ha' (hv he ▸ hb)⟩
  · rintro ⟨⟨a,ha,rfl⟩,h⟩
    exact ⟨a,⟨ha,fun h' => h ⟨a,h',rfl⟩⟩,rfl⟩

/-- The graph of a sequence, with the indicated set-theoretic indices. -/
def graph {ι : Type*} [Small.{u} ι] (v : ι → ZFSet.{u}) (f : ι → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun i => ZFSet.pair (v i) (f i)

@[simp] theorem pair_mem_graph {ι : Type*} [Small.{u} ι] {v f : ι → ZFSet.{u}} {x y : ZFSet.{u}} :
    ZFSet.pair x y ∈ graph v f ↔ ∃ i, v i = x ∧ f i = y := by
  simp [graph, ZFSet.mem_range, ZFSet.pair_inj]

/-- The range of an actual set of Kuratowski pairs. -/
def graphRange (R : ZFSet.{u}) : ZFSet.{u} :=
  (⋃₀ (⋃₀ R)).sep (fun y => ∃ x, ZFSet.pair x y ∈ R)

@[simp] theorem graphRange_graph {ι : Type*} [Small.{u} ι] (v f : ι → ZFSet.{u}) :
    graphRange (graph v f) = ZFSet.range f := by
  apply ZFSet.ext
  intro y
  simp only [graphRange, ZFSet.mem_sep, pair_mem_graph, ZFSet.mem_range]
  constructor
  · rintro ⟨_,x,i,_,he⟩
    exact ⟨_,he⟩
  · rintro ⟨i,rfl⟩
    refine ⟨?_,v i,i,rfl,rfl⟩
    apply ZFSet.mem_sUnion_of_mem (z := ({v i, f i} : ZFSet)) (ZFSet.mem_pair.2 (Or.inr rfl))
    apply ZFSet.mem_sUnion_of_mem (z := ZFSet.pair (v i) (f i))
    · exact ZFSet.mem_pair.2 (Or.inr rfl)
    · exact pair_mem_graph.2 ⟨i,rfl,rfl⟩

theorem subsetCode_iUnion {ι : Type*} [Small.{u} ι] (v : K → ZFSet.{u}) (f : ι → Set K) :
    subsetCode v (⋃ n, f n) = ZFSet.sUnion (ZFSet.range fun n => subsetCode v (f n)) := by
  apply ZFSet.ext
  intro z
  simp only [mem_subsetCode, mem_iUnion, ZFSet.mem_sUnion, ZFSet.mem_range]
  constructor
  · rintro ⟨x,⟨n,hx⟩,rfl⟩
    exact ⟨_,⟨n,rfl⟩, mem_subsetCode.2 ⟨_,hx,rfl⟩⟩
  · rintro ⟨_,⟨n,rfl⟩, hx⟩
    obtain ⟨a,ha,rfl⟩ := mem_subsetCode.1 hx
    exact ⟨_,⟨_,ha⟩,rfl⟩

/-- Set operations used to form the algebra and unions of internal sequences. -/
structure SetOperations (W : Set ZFSet.{u}) : Prop where
  transitive : ∀ {x y}, y ∈ W → x ∈ y → x ∈ W
  diff_mem : ∀ {x y}, x ∈ W → y ∈ W → x \ y ∈ W
  pair_mem : ∀ {x y : ZFSet.{u}}, x ∈ W → y ∈ W → ({x,y} : ZFSet) ∈ W
  sUnion_mem : ∀ {x : ZFSet.{u}}, x ∈ W → ZFSet.sUnion x ∈ W
  range_mem : ∀ {r}, r ∈ W → graphRange r ∈ W

variable {W : Set ZFSet.{u}} {v : K → ZFSet.{u}}

/-- The Boolean algebra of subsets whose ZFC codes are in the given class. -/
def internalAlgebra (hW : SetOperations W) (hv : Function.Injective v)
    (hK : subsetCode v univ ∈ W) : BooleanSubalgebra (Set K) where
  carrier := {S | subsetCode v S ∈ W}
  supClosed' := by
    intro S hS T hT
    change subsetCode v (S ∪ T) ∈ W
    rw [subsetCode_union, ← ZFSet.sUnion_pair]
    exact hW.sUnion_mem (hW.pair_mem hS hT)
  infClosed' := by
    intro S hS T hT
    change subsetCode v (S ∩ T) ∈ W
    have he : S ∩ T = S \ (S \ T) := by ext; simp
    rw [he, subsetCode_diff hv, subsetCode_diff hv]
    exact hW.diff_mem hS (hW.diff_mem hS hT)
  compl_mem' := by
    intro S hS
    change subsetCode v Sᶜ ∈ W
    have he : Sᶜ = (Set.univ : Set K) \ S := by ext; simp
    rw [he, subsetCode_diff hv]
    exact hW.diff_mem hK hS
  bot_mem' := by
    change subsetCode v ∅ ∈ W
    have he : (∅ : Set K) = (Set.univ : Set K) \ Set.univ := by simp
    rw [he, subsetCode_diff hv]
    exact hW.diff_mem hK hK

/-- The natural numbers as von Neumann ordinals. -/
def natCode (n : ℕ) : ZFSet.{u} := ZFSet.mk (PSet.ofNat n)

/-- Closure under external ω-sequences, expressed by membership of their graphs. -/
def ClosedOmega (W : Set ZFSet.{u}) : Prop :=
  ∀ f : ℕ → ZFSet.{u}, (∀ n, f n ∈ W) → graph natCode f ∈ W

theorem SetOperations.iUnion_mem (hW : SetOperations W) {ι : Type*} [Small.{u} ι]
    {e : ι → ZFSet.{u}} {f : ι → Set K} (h : graph e (fun n => subsetCode v (f n)) ∈ W) :
    subsetCode v (⋃ n, f n) ∈ W := by
  rw [subsetCode_iUnion, ← graphRange_graph e]
  exact hW.sUnion_mem (hW.range_mem h)

/-- Internal countable completeness gives external countable completeness if
the class contains every external ω-sequence of its members. -/
theorem countablyCompleteOn_of_closedOmega (hW : SetOperations W)
    (hv : Function.Injective v) (hK : subsetCode v univ ∈ W)
    (hω : ClosedOmega W) (I : Order.Ideal (internalAlgebra hW hv hK))
    (hi : ∀ f : ℕ → internalAlgebra hW hv hK,
      graph natCode (fun n => subsetCode v (f n).1) ∈ W → (∀ n, f n ∈ I) →
      ∃ a ∈ I, (a : Set K) = ⋃ n, (f n).1) :
    CountablyCompleteOn I := by
  have hg (f : ℕ → internalAlgebra hW hv hK) :=
    hω (fun n => subsetCode v (f n).1) (fun n => (f n).2)
  refine ⟨fun f => hW.iUnion_mem (hg f), ?_⟩
  intro f hf
  obtain ⟨a,ha,he⟩ := hi f (hg f) hf
  exact (Subtype.ext he : a = ⟨_,hW.iUnion_mem (hg f)⟩) ▸ ha

/-- External closure under ordinal sequences of length less than μ. -/
def ClosedSequences (W : Set ZFSet.{u}) (μ : Cardinal.{u}) : Prop :=
  ∀ δ : Ordinal.{u}, δ < μ.ord → ∀ f : δ.toType → ZFSet.{u},
    (∀ i, f i ∈ W) → graph ordinalValue f ∈ W

/-- Internal completeness of the ideal, restricted to ordinal sequences in the class. -/
def CompleteOnSequences (hW : SetOperations W) (hv : Function.Injective v)
    (hK : subsetCode v univ ∈ W) (I : Order.Ideal (internalAlgebra hW hv hK))
    (μ : Cardinal.{u}) : Prop :=
  ∀ δ : Ordinal.{u}, δ < μ.ord → ∀ f : δ.toType → internalAlgebra hW hv hK,
    graph ordinalValue (fun i => subsetCode v (f i).1) ∈ W → (∀ i, f i ∈ I) →
    ∃ a ∈ I, (a : Set K) = ⋃ i, (f i).1

/-- The completeness assertion of Lemma 5.4 after closure of the forcing extension. -/
theorem completeOn_of_closedSequences (hW : SetOperations W)
    (hv : Function.Injective v) (hK : subsetCode v univ ∈ W)
    {μ : Cardinal.{u}} (hclosed : ClosedSequences W μ)
    (I : Order.Ideal (internalAlgebra hW hv hK)) (hi : CompleteOnSequences hW hv hK I μ) :
    CompleteOn (internalAlgebra hW hv hK) I μ := by
  let A := internalAlgebra hW hv hK
  have hmem (J : Type u) (hJ : #J < μ) (f : J → A) :
      (⋃ j, (f j).1) ∈ A ∧ ((∀ j, f j ∈ I) → ∃ a ∈ I, (a : Set K) = ⋃ j, (f j).1) := by
    let δ := (#J).ord
    have hδ : δ < μ.ord := Cardinal.ord_lt_ord.mpr hJ
    obtain ⟨e⟩ : Nonempty (δ.toType ≃ J) := Cardinal.eq.mp (mk_ord_toType _)
    have hg := hclosed δ hδ (fun i => subsetCode v (f (e i)).1) (fun i => (f (e i)).2)
    have he : (⋃ i, (f (e i)).1) = ⋃ j, (f j).1 := by
      ext x
      simp only [mem_iUnion]
      exact ⟨fun ⟨_,h⟩ => ⟨_,h⟩, fun ⟨j,h⟩ => ⟨e.symm j, by simpa using h⟩⟩
    refine ⟨he ▸ hW.iUnion_mem hg, fun hf => ?_⟩
    obtain ⟨a,ha,he'⟩ := hi δ hδ (fun i => f (e i)) hg (fun i => hf (e i))
    exact ⟨a,ha,he'.trans he⟩
  refine ⟨fun J hJ f => (hmem J hJ f).1, ?_⟩
  intro J hJ f hf
  obtain ⟨a,ha,he⟩ := (hmem J hJ f).2 hf
  exact (Subtype.ext he : a = ⟨_,(hmem J hJ f).1⟩) ▸ ha

/-- The density and closure conclusion of Lemma 5.4 from the quotient seed map
and the external closure of the model and the dense image of the tail forcing. -/
theorem closedDense_of_closedSequences (hW : SetOperations W)
    (hv : Function.Injective v) (hK : subsetCode v univ ∈ W)
    {μ : Cardinal.{u}} (hclosed : ClosedSequences W μ)
    (I : Order.Ideal (internalAlgebra hW hv hK)) (hi : CompleteOnSequences hW hv hK I μ)
    {P : Type*} [PartialOrder P] [OrderBot P] (φ : IdealQuotient.Carrier I ↪o P)
    (hbot : φ (IdealQuotient.mk I ⊥) = ⊥) (E : Set P)
    (hpos : ∀ e ∈ E, e ≠ ⊥) (hd : ∀ p : P, p ≠ ⊥ → ∃ e ∈ E, e ≤ p)
    (hE : ClosedBelow μ E) (hrange : E ⊆ range φ) :
    let D := {a : internalAlgebra hW hv hK | a ∉ I ∧ φ (IdealQuotient.mk I a) ∈ E}
    (∀ a, a ∉ I → ∃ d ∈ D, d ≤ a) ∧ ClosedBelow μ D :=
  closedDense_of_quotient _ I (completeOn_of_closedSequences hW hv hK hclosed I hi)
    φ hbot E hpos hd hE hrange

end
end Extraction.InternalSets
