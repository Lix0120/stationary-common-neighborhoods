import StationaryPH.Threading.Rows
import StationaryPH.Stationary
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Interval.Finset.Nat

/-! A nontrivial coherent family on ω₁. -/

namespace Threading
namespace FiniteToOne

open Set Cardinal
universe u
variable {K : Type u} [LinearOrder K]

/-- The coordinates of disagreement on the common initial segment. -/
def disagreements {a b : K} (f : Row a ℕ) (g : Row b ℕ) : Set K :=
  {x | ∃ hx : x < a, ∃ hy : x < b, f ⟨x,hx⟩ ≠ g ⟨x,hy⟩}

private theorem disagreements_comm {a b : K} (f : Row a ℕ) (g : Row b ℕ) :
    disagreements f g = disagreements g f := by
  ext x
  exact ⟨fun ⟨ha,hb,h⟩ => ⟨hb,ha,h.symm⟩,fun ⟨hb,ha,h⟩ => ⟨ha,hb,h.symm⟩⟩

structure FiniteRow (a : K) where
  row : Row a ℕ
  small : ∀ r : ℕ, {x : K | ∃ h : x < a, row ⟨x,h⟩ ≤ r}.Finite

private noncomputable def first {a : K} (e : Iio a ↪ ℕ) (x : Iio a) : Iio a := by
  classical
  have h : ∃ n, ∃ y : Iio a, e y = n ∧ x ≤ y := ⟨e x,x,rfl,le_rfl⟩
  exact (Nat.find_spec h).choose

private theorem first_spec {a : K} (e : Iio a ↪ ℕ) (x : Iio a) :
    x ≤ first e x ∧ ∀ y : Iio a, x ≤ y → e (first e x) ≤ e y := by
  classical
  have h : ∃ n, ∃ y : Iio a, e y = n ∧ x ≤ y := ⟨e x,x,rfl,le_rfl⟩
  have hx := (Nat.find_spec h).choose_spec
  exact ⟨hx.2,fun y hy => hx.1 ▸ Nat.find_min' h ⟨y,rfl,hy⟩⟩

private noncomputable def nextRow {a : K} (e : Iio a ↪ ℕ) (p : (y : Iio a) → FiniteRow y.val) (x : Iio a) : ℕ :=
  if h : x.val < (first e x).val then max (e (first e x)) ((p (first e x)).row ⟨x.val,h⟩) else e (first e x)

private theorem small_nextRow {a : K} (e : Iio a ↪ ℕ) (p : (y : Iio a) → FiniteRow y.val) (r : ℕ) :
    {x : K | ∃ h : x < a, nextRow e p ⟨x,h⟩ ≤ r}.Finite := by
  let Y := e ⁻¹' Iic r
  have hy : Y.Finite := (Set.finite_Iic r).preimage e.injective.injOn
  let E (y : Iio a) := {y.val} ∪ {x | ∃ h : x < y.val, (p y).row ⟨x,h⟩ ≤ r}
  have hE (y : Iio a) : (E y).Finite := (finite_singleton y.val).union ((p y).small r)
  apply (hy.biUnion (fun y _ => hE y)).subset
  rintro x ⟨hx,hxr⟩
  let t : Iio a := ⟨x,hx⟩
  let y := first e t
  change (if h : x < y.val then max (e y) ((p y).row ⟨x,h⟩) else e y) ≤ r at hxr
  by_cases h : x < y.val
  · have he : max (e y) ((p y).row ⟨x,h⟩) ≤ r := by simpa only [nextRow,dif_pos h] using hxr
    exact mem_iUnion.mpr ⟨y,mem_iUnion.mpr ⟨(le_max_left _ _).trans he,Or.inr ⟨h,(le_max_right _ _).trans he⟩⟩⟩
  · have he : e y ≤ r := by simpa only [nextRow,dif_neg h] using hxr
    exact mem_iUnion.mpr ⟨y,mem_iUnion.mpr ⟨he,Or.inl (le_antisymm (first_spec e t).1 (le_of_not_gt h))⟩⟩

private theorem agrees_nextRow {a : K} (e : Iio a ↪ ℕ) (p : (y : Iio a) → FiniteRow y.val)
    (hpair : ∀ y z, (disagreements (p y).row (p z).row).Finite) (b : Iio a) :
    (disagreements (nextRow e p) (p b).row).Finite := by
  let r := e b
  let Y := e ⁻¹' Iic r
  have hy : Y.Finite := (Set.finite_Iic r).preimage e.injective.injOn
  let E (y : Iio a) := {y.val} ∪ {x | ∃ h : x < y.val, (p y).row ⟨x,h⟩ ≤ r} ∪ disagreements (p y).row (p b).row
  have hE (y : Iio a) : (E y).Finite := ((finite_singleton y.val).union ((p y).small r)).union (hpair y b)
  apply (hy.biUnion (fun y _ => hE y)).subset
  rintro x ⟨hx,hxb,he⟩
  let t : Iio a := ⟨x,hx⟩
  let y := first e t
  change (if h : x < y.val then max (e y) ((p y).row ⟨x,h⟩) else e y) ≠ (p b).row ⟨x,hxb⟩ at he
  have hyr : e y ≤ r := (first_spec e t).2 b hxb.le
  refine mem_iUnion.mpr ⟨y,mem_iUnion.mpr ⟨hyr,?_⟩⟩
  by_cases h : x < y.val
  · by_cases hsmall : (p y).row ⟨x,h⟩ ≤ r
    · exact Or.inl (Or.inr ⟨h,hsmall⟩)
    · apply Or.inr
      refine ⟨h,hxb,?_⟩
      simpa only [nextRow, dif_pos h, max_eq_right (hyr.trans (le_of_not_ge hsmall))] using he
  · exact Or.inl (Or.inl (le_antisymm (first_spec e t).1 (le_of_not_gt h)))

/-- On a well-order with countable initial segments there is a coherent system of finite-to-one rows. -/
theorem exists_coherent [WellFoundedLT K] (hc : ∀ a : K, Countable (Iio a)) :
    ∃ p : (a : K) → FiniteRow a, ∀ a b, (disagreements (p a).row (p b).row).Finite := by
  classical
  let e (a : K) : Iio a ↪ ℕ := letI := hc a; Classical.choice (nonempty_embedding_nat _)
  let p : (a : K) → FiniteRow a := wellFounded_lt.fix fun a prev =>
    ⟨nextRow (e a) (fun j => prev j.val j.prop),small_nextRow _ _⟩
  have hp (a : K) : (p a).row = nextRow (e a) (fun j => p j.val) :=
    congrArg FiniteRow.row (WellFounded.fix_eq _ _ _)
  have hbelow (a : K) : ∀ b < a, (disagreements (p a).row (p b).row).Finite := by
    induction a using (wellFounded_lt (α := K)).induction with
    | h a ih =>
      intro b hb
      rw [hp a]
      apply agrees_nextRow (e a) (fun j => p j.val) _ ⟨b,hb⟩
      intro y z
      rcases lt_trichotomy y.val z.val with h | h | h
      · rw [disagreements_comm]
        exact ih z.val z.prop y.val h
      · obtain rfl : y = z := Subtype.ext h
        exact finite_empty.subset fun _ ⟨_,_,h⟩ => h rfl
      · exact ih y.val y.prop z.val h
  refine ⟨p,fun a b => ?_⟩
  rcases lt_trichotomy a b with h | rfl | h
  · rw [disagreements_comm]; exact hbelow b a h
  · exact finite_empty.subset fun _ ⟨_,_,h⟩ => h rfl
  · exact hbelow a b h

/-- A global trivializer would have finite fibers, contradicting uncountability of K. -/
theorem no_global [Uncountable K] (bounded : ∀ f : ℕ → K, ∃ a, ∀ n, f n < a)
    (p : (a : K) → FiniteRow a) (g : K → ℕ) :
    ¬∀ a, {x : Iio a | (p a).row x ≠ g x.val}.Finite := by
  classical
  intro hg
  let U (m : ℕ) := {x : K | g x = m}
  have hf (m) : (U m).Finite := by
    by_contra h
    let e : ℕ ↪ U m := Set.Infinite.natEmbedding (U m) h
    let f (j : ℕ) : K := (e j).val
    obtain ⟨a,ha⟩ := bounded f
    have hinj : Function.Injective f := fun _ _ he => e.injective (Subtype.ext he)
    apply Set.infinite_range_of_injective hinj
    apply (((p a).small m).union ((hg a).image Subtype.val)).subset
    rintro x ⟨j,rfl⟩
    by_cases he : (p a).row ⟨f j,ha j⟩ = g (f j)
    · exact Or.inl ⟨ha j,he.le.trans (e j).prop.le⟩
    · exact Or.inr ⟨⟨f j,ha j⟩,he,rfl⟩
  have hh : (univ : Set K) ⊆ ⋃ m, U m := fun x _ => mem_iUnion.mpr ⟨g x,rfl⟩
  exact not_countable_univ ((countable_iUnion (fun m => (hf m).countable)).mono hh)

end FiniteToOne
end Threading
