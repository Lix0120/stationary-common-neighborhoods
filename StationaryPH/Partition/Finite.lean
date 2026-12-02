import StationaryPH.Partition.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Sublists
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

namespace Partition

open Filter

universe u v

variable {P : Type u} [Preorder P] {C : Type v}

/-- The subtuples of a fixed tuple form a finite type, including for repeated coordinates. -/
private abbrev Subtuple (r : ℕ) (t : List P) := {s : Tuple P r // s.val.Sublist t}

private instance (r : ℕ) (t : List P) : Finite (Subtuple r t) := by
  classical
  let f (s : Subtuple r t) : ↥t.sublists.toFinset :=
    ⟨s.1.val, List.mem_toFinset.mpr (List.mem_sublists.mpr s.2)⟩
  apply Finite.of_injective f
  intro s t h
  apply Subtype.ext
  apply Tuple.ext
  exact congrArg Subtype.val h

private def restrictTuple {r : ℕ} (s : Tuple P (r + 1)) (hs : s.val.length ≤ r) :
    Tuple P r := ⟨s.val, s.pos, hs⟩

private def initFlag {r : ℕ} (f : Flag P (r + 1)) : Flag P r where
  face j := restrictTuple (f.face j.castSucc) (by
    rw [f.length_eq]
    exact j.isLt)
  length_eq j := f.length_eq j.castSucc
  sub i j hij := f.sub _ _ hij

omit [Preorder P] in
private theorem finiteColor [Finite C] (U : Ultrafilter P) (d : P → C) :
    ∃ i : C, ∀ᶠ x in (U : Filter P), d x = i :=
  Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun x => ⟨d x, rfl⟩)

/-- Induction on the tuple length, starting with the empty flag. -/
private theorem finiteFlags [Finite C] (U : Ultrafilter P)
    (hU : (U : Filter P) ≤ atTop) (r : ℕ) (c : (Fin r → P) → C) :
    ∃ F : Tuple P r → P,
      (∀ s, ∀ p ∈ s.val, p ≤ F s) ∧
      (∀ s t : Tuple P r, s.val.Sublist t.val → F s ≤ F t) ∧
      ∃ i : C, ∀ f : Flag P r, c (fun j => F (f.face j)) = i := by
  classical
  induction r with
  | zero =>
    have hempty (s : Tuple P 0) : False := (Nat.not_lt_of_ge s.le) s.pos
    refine ⟨fun s => (hempty s).elim, fun s => (hempty s).elim, fun s => (hempty s).elim,
      c Fin.elim0, ?_⟩
    intro f
    exact congrArg c (Subsingleton.elim _ _)
  | succ r ih =>
    -- The ultrafilter gives the color of every prefix.
    choose d hd using fun a : Fin r → P => finiteColor U (fun x => c (Fin.snoc a x))
    obtain ⟨F, hbound, hmono, i, hi⟩ := ih d
    -- For each t, intersect the upper cones and the color fibers indexed by its subtuples.
    have hchoose (t : Tuple P (r + 1)) :
        ∃ x : P, (∀ p ∈ t.val, p ≤ x) ∧
          (∀ s : Subtuple r t.val, F s.1 ≤ x) ∧
          ∀ a : Fin r → Subtuple r t.val,
            c (Fin.snoc (fun j => F (a j).1) x) = d (fun j => F (a j).1) := by
      have entries : ∀ᶠ x in (U : Filter P), ∀ p ∈ t.val.toFinset, p ≤ x :=
        (eventually_all_finset _).mpr fun p _ => hU (eventually_ge_atTop p)
      have bounds : ∀ᶠ x in (U : Filter P), ∀ s : Subtuple r t.val, F s.1 ≤ x :=
        eventually_all.mpr fun s => hU (eventually_ge_atTop (F s.1))
      have colors : ∀ᶠ x in (U : Filter P), ∀ a : Fin r → Subtuple r t.val,
          c (Fin.snoc (fun j => F (a j).1) x) = d (fun j => F (a j).1) :=
        eventually_all.mpr fun a => hd (fun j => F (a j).1)
      simpa using (entries.and (bounds.and colors)).exists
    choose top htop using hchoose
    let G (s : Tuple P (r + 1)) :=
      if hs : s.val.length ≤ r then F (restrictTuple s hs) else top s
    refine ⟨G, ?_, ?_, i, ?_⟩
    · intro s p hp
      by_cases hs : s.val.length ≤ r
      · simpa [G, hs] using hbound (restrictTuple s hs) p hp
      · simpa [G, hs] using (htop s).1 p hp
    · intro s t hst
      by_cases ht : t.val.length ≤ r
      · have hs := hst.length_le.trans ht
        simpa [G, hs, ht] using hmono (restrictTuple s hs) (restrictTuple t ht) hst
      · by_cases hs : s.val.length ≤ r
        · simpa [G, hs, ht] using (htop t).2.1 ⟨restrictTuple s hs, hst⟩
        · have hst' : s = t := by
            apply Tuple.ext
            apply hst.eq_of_length_le
            have := t.le
            omega
          rw [hst']
    · intro f
      let t := f.face (Fin.last r)
      have ht : ¬ t.val.length ≤ r := by simp [t, f.length_eq]
      let a (j : Fin r) : Subtuple r t.val :=
        ⟨(initFlag f).face j, f.sub _ _ (Fin.le_last _)⟩
      have heq : (fun j => G (f.face j)) = Fin.snoc (fun j => F (a j).1) (top t) := by
        funext j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · rw [Fin.snoc_last]
          exact dif_neg ht
        · have hk : (f.face k.castSucc).val.length ≤ r := by rw [f.length_eq]; exact k.isLt
          simp [G, hk, a, initFlag]
      rw [heq, (htop t).2.2 a]
      exact hi (initFlag f)

/-- Lemma 6.3. Finite-color partition hypotheses on nonempty directed quasi-orders. -/
theorem ph_finite [Nonempty P] [IsDirected P (· ≤ ·)] [Finite C] (n : ℕ) : PH P n C := by
  intro c
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter P)
  obtain ⟨F, hbound, hmono, i, hi⟩ := finiteFlags U hU (n + 1) c
  exact ⟨F, ⟨fun p => hbound (singleton p) p (by simp [singleton]), hmono⟩, i, hi⟩

#print axioms ph_finite

end Partition
