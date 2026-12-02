import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Order.SuccPred.Basic
import Mathlib.Tactic.Push
import Mathlib.Order.WellFounded

namespace Coherence.OrdinalCovers
open Set Order Topology Filter
universe u v
noncomputable section
variable {K : Type u} {I : Type v} [LinearOrder K] [WellFoundedLT K] [OrderBot K]
    [SuccOrder K] [NoMaxOrder K] [TopologicalSpace K] [OrderTopology K]

/-- A cover by open sets indexed by I. -/
structure Cover (K : Type u) [TopologicalSpace K] (I : Type v) where
  obj : I → Set K
  isOpen : ∀ i, IsOpen (obj i)
  covers : ∀ x, ∃ i, x ∈ obj i

variable (U : Cover K I)

omit [WellFoundedLT K] [OrderBot K] in
theorem isOpen_initial (a : K) : IsOpen (Iic a) := by
  rw [← Iio_succ]; exact isOpen_Iio

def piecewiseIic (a : K) (f g : LocallyConstant K I) : LocallyConstant K I where
  toFun x := if x ≤ a then f x else g x
  isLocallyConstant := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro x
    by_cases hx : x ≤ a
    · filter_upwards [(isOpen_initial a).mem_nhds hx,f.isLocallyConstant.eventually_eq x] with y hy h
      simpa only [if_pos (show y ≤ a from hy),if_pos hx] using h
    · filter_upwards [isOpen_Ioi.mem_nhds (lt_of_not_ge hx),g.isLocallyConstant.eventually_eq x] with y hy h
      simpa only [if_neg (not_le_of_gt (show a < y from hy)),if_neg hx] using h

/-- Every open cover of [0,b] has a disjoint clopen refinement, given by the fibers of f. -/
theorem bounded_selection (b : K) : ∃ f : LocallyConstant K I, ∀ x ≤ b, x ∈ U.obj (f x) := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    obtain ⟨i,hi⟩ := U.covers b
    by_cases hb : b = ⊥
    · exact ⟨LocallyConstant.const _ i,fun x hx => (le_antisymm hx (hb ▸ bot_le) : x = b) ▸ hi⟩
    obtain ⟨a,hab,ha⟩ := (SuccOrder.hasBasis_nhds_Ioc_of_exists_lt ⟨⊥,bot_lt_iff_ne_bot.2 hb⟩).mem_iff.1
      ((U.isOpen i).mem_nhds hi)
    obtain ⟨f,hf⟩ := ih a hab
    refine ⟨piecewiseIic a f (LocallyConstant.const _ i),fun x hx => ?_⟩
    change x ∈ U.obj (if x ≤ a then f x else i)
    split_ifs with h
    · exact hf x h
    · exact ha ⟨lt_of_not_ge h,hx⟩

omit [NoMaxOrder K] in
/-- If an ordinal has uncountable cofinality, every open cover contains intervals (a,b]
for a common a and arbitrarily large b. -/
theorem tail_refinement (bound : ∀ f : ℕ → K, BddAbove (range f)) :
    ∃ a : K, ∀ b : K, ∃ i, Ioc a b ⊆ U.obj i := by
  classical
  by_contra! bad
  choose g hg using bad
  have grow (a : K) : a < g a := by
    obtain ⟨i,hi⟩ := U.covers a
    obtain ⟨x,hx,_⟩ := Set.not_subset.1 (hg a i)
    exact hx.1.trans_le hx.2
  let f : ℕ → K := Nat.rec ⊥ fun _ a => g a
  let B := upperBounds (range f)
  have ne : B.Nonempty := bound f
  let d := wellFounded_lt.min B ne
  have hd : d ∈ B := WellFounded.min_mem _ _ _
  have le_d (n : ℕ) : f n ≤ d := hd (mem_range_self n)
  have hd₀ : ⊥ < d := (grow (f 0)).trans_le (le_d 1)
  obtain ⟨i,hi⟩ := U.covers d
  obtain ⟨a,had,ha⟩ := (SuccOrder.hasBasis_nhds_Ioc_of_exists_lt ⟨⊥,hd₀⟩).mem_iff.1
    ((U.isOpen i).mem_nhds hi)
  have not_upper : a ∉ B := fun h => WellFounded.not_lt_min _ B ne h had
  obtain ⟨n,hn⟩ : ∃ n, a < f n := by
    by_contra! H
    exact not_upper (fun y ⟨n,he⟩ => he ▸ H n)
  obtain ⟨x,hx,hbad⟩ := Set.not_subset.1 (hg (f n) i)
  exact hbad (ha ⟨hn.trans hx.1,hx.2.trans (le_d (n+1))⟩)

/-- On an ordinal of countable cofinality every open cover has a disjoint clopen refinement. -/
theorem countable_selection (b : ℕ → K) (hb : ∀ x, ∃ n, x ≤ b n) :
    ∃ f : LocallyConstant K I, ∀ x, x ∈ U.obj (f x) := by
  classical
  let k (x : K) := Nat.find (hb x)
  have hk (x : K) := Nat.find_spec (hb x)
  have lc : IsLocallyConstant k := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    have local_bound (m : ℕ) : ∀ᶠ y in 𝓝 x, y ≤ b m ↔ x ≤ b m := by
      by_cases h : x ≤ b m
      · filter_upwards [(isOpen_initial (b m)).mem_nhds h] with y hy
        exact iff_of_true hy h
      · filter_upwards [isOpen_Ioi.mem_nhds (lt_of_not_ge h)] with y hy
        exact iff_of_false (not_le_of_gt hy) h
    have all_bounds := (eventually_all_finset (Finset.range (k x+1))).2 (fun m _ => local_bound m)
    filter_upwards [all_bounds] with y hy
    have least : k y ≤ k x := Nat.find_min' (hb y)
      ((hy _ (Finset.mem_range.2 (Nat.lt_succ_self _))).2 (hk x))
    exact le_antisymm least (Nat.find_min' (hb x) ((hy _ (Finset.mem_range.2
      (Nat.lt_succ_of_le least))).1 (hk y)))
  choose f hf using fun n => bounded_selection U (b n)
  refine ⟨⟨fun x => f (k x) x,?_⟩,fun x => hf (k x) x (hk x)⟩
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [lc.eventually_eq x,(f (k x)).isLocallyConstant.eventually_eq x] with y hy he
  exact hy.symm ▸ he

/-- An open cover admits either a disjoint clopen refinement or a disjoint clopen head
and the nested clopen intervals (a,b] on its tail. -/
theorem refinement :
    (∃ f : LocallyConstant K I, ∀ x, x ∈ U.obj (f x)) ∨
    (∃ a : K, (∃ f : LocallyConstant K I, ∀ x ≤ a, x ∈ U.obj (f x)) ∧
      ∀ b : K, ∃ i, Ioc a b ⊆ U.obj i) := by
  classical
  by_cases h : ∀ b : ℕ → K, BddAbove (range b)
  · obtain ⟨a,ha⟩ := tail_refinement U h
    exact Or.inr ⟨a,bounded_selection U a,ha⟩
  · push_neg at h
    obtain ⟨b,hb⟩ := h
    apply Or.inl
    apply countable_selection U b
    intro x
    by_contra! H
    exact hb ⟨x,fun y ⟨n,he⟩ => he ▸ (H n).le⟩

end
end Coherence.OrdinalCovers
