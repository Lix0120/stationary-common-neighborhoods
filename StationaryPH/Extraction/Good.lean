import StationaryPH.Extraction.Basic

namespace Extraction

open Set
universe u v
variable {α : Type u} {I : Ideal α} {C : Type v} {c : PairColoring α C} {i : C} {B : ℕ → Set α}

theorem good_empty (hB : FrequentSeq I c i B) : Good I c i B ∅ :=
  ⟨0, fun m _ => by simpa using hB.pos m⟩

/-- For a fixed finite set, only the tests `D(F,m)` are needed. -/
theorem exceptional_null_of_frequency (hc : I.CountablyComplete) (F : Finset α)
    (hf : ∀ n m, n < m → I.Pos (gamma c i (B m) F) →
      I.Null {z | z ∈ B n ∧ I.Null (neighbors c i z ∩ gamma c i (B m) F)}) :
    I.Null (exceptional I c i B F) := by
  classical
  by_cases hF : Good I c i B F
  · obtain ⟨m₀, hm₀⟩ := hF
    let E (n m : ℕ) : Set α :=
      if max m₀ (n + 1) ≤ m then
        {z | z ∈ B n ∧ I.Null (neighbors c i z ∩ gamma c i (B m) F)}
      else ∅
    have hE (n m : ℕ) : I.Null (E n m) := by
      dsimp only [E]
      split
      · rename_i h
        exact hf n m ((le_max_right _ _).trans h) (hm₀ m ((le_max_left _ _).trans h))
      · exact I.empty
    apply I.subset _ (hc _ fun n => hc _ (hE n))
    intro z hz
    obtain ⟨hzB, _, hbad⟩ := hz
    obtain ⟨n, hn⟩ := mem_iUnion.mp hzB
    apply mem_iUnion.mpr
    refine ⟨n, ?_⟩
    by_contra hout
    apply hbad
    refine ⟨max m₀ (n + 1), fun m hm => ?_⟩
    rw [gamma_insert]
    intro hnull
    apply hout
    exact mem_iUnion.mpr ⟨m, by simpa only [E, if_pos hm, mem_setOf_eq] using And.intro hn hnull⟩
  · apply I.subset _ I.empty
    exact fun _ hz => (hF hz.2.1).elim

/-- Lemma 4.3. For each finite `F`, the exceptional set `E_F` is in the ideal. -/
theorem exceptional_null (hc : I.CountablyComplete) (hB : FrequentSeq I c i B) (F : Finset α) :
    I.Null (exceptional I c i B F) :=
  exceptional_null_of_frequency hc F fun n m hnm hF =>
    hB.freq n m hnm _ hF (fun _ hz => hz.1)

end Extraction
