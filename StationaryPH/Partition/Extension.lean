import StationaryPH.Partition.Basic

namespace Partition

variable {P : Type*}

/-- Insert `x` after rank `k` in an increasing sequence of sublists. -/
private def insertAfter (u : ℕ → List P) (x : P) (k i : ℕ) : List P :=
  if i ≤ k then u i else x :: u (i - 1)

private theorem insertAfter_length {u : ℕ → List P} (hu : ∀ i, (u i).length = i)
    (x : P) (k i : ℕ) : (insertAfter u x k i).length = i := by
  unfold insertAfter
  split
  · exact hu i
  · simp only [List.length_cons, hu]
    omega

private theorem insertAfter_sublist {u : ℕ → List P}
    (hu : ∀ i j, i ≤ j → (u i).Sublist (u j)) (x : P) (k i j : ℕ) (h : i ≤ j) :
    (insertAfter u x k i).Sublist (insertAfter u x k j) := by
  unfold insertAfter
  split_ifs with hi hj hj
  · exact hu i j h
  · exact (hu i (j - 1) (by omega)).cons x
  · omega
  · exact (hu (i - 1) (j - 1) (by omega)).cons₂ x

private theorem exists_chain_of_sublist [Nonempty P] {s t : List P} (h : s.Sublist t) :
    ∃ u : ℕ → List P, (∀ i, (u i).length = i) ∧
      (∀ i j, i ≤ j → (u i).Sublist (u j)) ∧ u s.length = s ∧ u t.length = t := by
  induction h with
  | slnil =>
    refine ⟨fun i => List.replicate i (Classical.arbitrary P), by simp, ?_, rfl, rfl⟩
    exact fun i j hij => (List.replicate_sublist_replicate _).2 hij
  | @cons s t x h ih =>
    obtain ⟨u, hl, hm, hs, ht⟩ := ih
    refine ⟨insertAfter u x t.length, insertAfter_length hl x _, insertAfter_sublist hm x _,
      ?_, ?_⟩
    · simpa [insertAfter, h.length_le] using hs
    · simp [insertAfter, ht]
  | @cons₂ s t x _ ih =>
    obtain ⟨u, hl, hm, hs, ht⟩ := ih
    refine ⟨insertAfter u x 0, insertAfter_length hl x _, insertAfter_sublist hm x _,
      ?_, ?_⟩
    · simp [insertAfter, hs]
    · simp [insertAfter, ht]

/-- Every pair of comparable tuples is in a full flag. -/
theorem Flag.exists_of_sublist [Nonempty P] {r : ℕ} (s t : Tuple P r)
    (h : s.val.Sublist t.val) :
    ∃ (f : Flag P r) (i j : Fin r), i ≤ j ∧ f.face i = s ∧ f.face j = t := by
  obtain ⟨u, hl, hm, hs, ht⟩ := exists_chain_of_sublist h
  let f : Flag P r := {
    face := fun i => ⟨u (i.val + 1), by rw [hl]; omega, by rw [hl]; omega⟩
    length_eq := fun i => hl _
    sub := fun i j hij => hm _ _ (Nat.succ_le_succ hij) }
  have index (v : Tuple P r) : v.val.length - 1 < r := by
    have := v.pos
    have := v.le
    omega
  refine ⟨f, ⟨_, index s⟩, ⟨_, index t⟩, Nat.sub_le_sub_right h.length_le 1, ?_, ?_⟩
  · apply Tuple.ext
    change u (s.val.length - 1 + 1) = s.val
    rwa [Nat.sub_add_cancel s.pos]
  · apply Tuple.ext
    change u (t.val.length - 1 + 1) = t.val
    rwa [Nat.sub_add_cancel t.pos]

end Partition
