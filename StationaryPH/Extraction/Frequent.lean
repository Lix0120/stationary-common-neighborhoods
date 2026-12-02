import StationaryPH.Extraction.Basic
import Mathlib.Order.Monotone.Basic

namespace Extraction

universe u v

variable {α : Type u} {I : Ideal α} {c : PairColoring α}

private theorem exists_sequence {V : Type*} (start : V) (R : ℕ → V → V → Prop)
    (h : ∀ n a, ∃ b, R n a b) :
    ∃ f : ℕ → V, f 0 = start ∧ ∀ n, R n (f n) (f (n + 1)) := by
  choose step hstep using h
  let f : ℕ → V := Nat.rec start (fun n v => step n v)
  exact ⟨f, rfl, fun n => hstep n (f n)⟩

/-- Frequency with the second coordinate restricted to the given family of positive sets. -/
def FreqOn {L : Type v} (I : Ideal α) (P : Set α → Prop) (c : PairColoring α L) (i : L)
    (A B : Set α) : Prop :=
  ∀ D : Set α, P D → D ⊆ B → I.Null {z | z ∈ A ∧ I.Null (neighbors c i z ∩ D)}

/-- Density and countable closure in a family of positive sets. -/
structure DenseOn (P : Set α → Prop) (𝒟 : Set (Set α)) : Prop where
  pos : ∀ {A}, A ∈ 𝒟 → P A
  dense : ∀ {A}, P A → ∃ D ∈ 𝒟, D ⊆ A
  closed : ∀ D : ℕ → Set α, (∀ n, D n ∈ 𝒟) → (∀ n, D (n+1) ⊆ D n) →
    ∃ L ∈ 𝒟, ∀ n, L ⊆ D n

variable {P : Set α → Prop}

def ContainsPair {L : Type v} (I : Ideal α) (P : Set α → Prop) (c : PairColoring α L) (i : L) (A : Set α) : Prop :=
  ∃ C D : Set α, P C ∧ P D ∧ C ⊆ A ∧ D ⊆ A ∧ FreqOn I P c i C D

theorem ContainsPair.mono {L : Type v} {c : PairColoring α L} {i : L} {A A' : Set α} (h : ContainsPair I P c i A)
    (hsub : A ⊆ A') : ContainsPair I P c i A' := by
  obtain ⟨C, D, hC, hD, hCA, hDA, hCD⟩ := h
  exact ⟨C, D, hC, hD, hCA.trans hsub, hDA.trans hsub, hCD⟩

private theorem exists_frequent_pair
    (hc : I.CountablyComplete) (hs : ∀ x : α, I.Null {x})
    (hpos : ∀ {A}, P A → I.Pos A)
    (hex : ∀ n C D, P C → P D → let E := {z | z ∈ C ∧ I.Null (neighbors c n z ∩ D)}
      I.Pos E → P E)
    {𝒟 : Set (Set α)} (hD : DenseOn P 𝒟) (A : Set α) (hA : P A) :
    ∃ i, ContainsPair I P c i A := by
  classical
  by_contra! h
  obtain ⟨D₀, hD₀, hD₀A⟩ := hD.dense hA
  let V := {D : Set α // D ∈ 𝒟 ∧ D ⊆ A}
  let R (n : ℕ) (a b : V × V) := b.1.1 ⊆ a.1.1 ∧ b.2.1 ⊆ a.2.1 ∧
    ∀ x ∈ b.1.1, I.Null (neighbors c n x ∩ b.2.1)
  have step (n : ℕ) (a : V × V) : ∃ b : V × V, R n a b := by
    have hfail : ¬ FreqOn I P c n a.1.1 a.2.1 := fun hfreq =>
      h n ⟨a.1.1, a.2.1, hD.pos a.1.2.1, hD.pos a.2.2.1, a.1.2.2, a.2.2.2, hfreq⟩
    unfold FreqOn at hfail
    push_neg at hfail
    obtain ⟨D', hD', hsub, hE⟩ := hfail
    obtain ⟨C, hC, hCE⟩ := hD.dense (hex n _ D' (hD.pos a.1.2.1) hD' hE)
    obtain ⟨D, hDmem, hDD'⟩ := hD.dense hD'
    have hCa : C ⊆ a.1.1 := fun x hx => (hCE hx).1
    have hDa := hDD'.trans hsub
    refine ⟨(⟨C, hC, hCa.trans a.1.2.2⟩, ⟨D, hDmem, hDa.trans a.2.2.2⟩), hCa, hDa, ?_⟩
    intro x hx
    exact I.subset (Set.inter_subset_inter_right _ hDD') (hCE hx).2
  let start : V := ⟨D₀, hD₀, hD₀A⟩
  obtain ⟨f, _, hf⟩ := exists_sequence (start, start) R step
  obtain ⟨C, hC, hCf⟩ := hD.closed (fun n => (f n).1.1) (fun n => (f n).1.2.1)
    (fun n => (hf n).1)
  obtain ⟨D, hd, hDf⟩ := hD.closed (fun n => (f n).2.1) (fun n => (f n).2.2.1)
    (fun n => (hf n).2.1)
  have hCne : C.Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    rintro rfl
    exact hpos (hD.pos hC) I.empty
  obtain ⟨x, hx⟩ := hCne
  have hnull (n : ℕ) : I.Null (neighbors c n x ∩ D) :=
    I.subset (Set.inter_subset_inter_right _ (hDf (n + 1))) ((hf n).2.2 x (hCf (n + 1) hx))
  apply hpos (hD.pos hd)
  apply I.subset _ (I.union (hs x) (hc _ hnull))
  intro y hy
  by_cases hxy : x = y
  · exact Or.inl (Set.mem_singleton_iff.mpr hxy.symm)
  · let p : {p : Sym2 α // ¬ p.IsDiag} :=
      ⟨Sym2.mk (x, y), fun e => hxy (Sym2.mk_isDiag_iff.mp e)⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨c p, ⟨hxy, rfl⟩, hy⟩)

private theorem exists_color_of_frequent_pairs
    (h₀ : P Set.univ) {𝒟 : Set (Set α)} (hD : DenseOn P 𝒟)
    (pairs : ∀ A, P A → ∃ i, ContainsPair I P c i A) :
    ∃ (i : ℕ) (A : Set α), P A ∧ ∀ U ⊆ A, P U → ContainsPair I P c i U := by
  classical
  by_contra! h
  obtain ⟨A₀, hA₀, _⟩ := hD.dense h₀
  let R (n : ℕ) (a b : 𝒟) := b.1 ⊆ a.1 ∧ ¬ ContainsPair I P c n b.1
  have step (n : ℕ) (a : 𝒟) : ∃ b : 𝒟, R n a b := by
    obtain ⟨U, hUa, hU, hpair⟩ := h n a.1 (hD.pos a.2)
    obtain ⟨b, hb, hbU⟩ := hD.dense hU
    exact ⟨⟨b, hb⟩, hbU.trans hUa, fun h => hpair (h.mono hbU)⟩
  obtain ⟨f, _, hf⟩ := exists_sequence ⟨A₀, hA₀⟩ R step
  obtain ⟨A, hA, hAf⟩ := hD.closed (fun n => (f n).1) (fun n => (f n).2)
    (fun n => (hf n).1)
  obtain ⟨i, hi⟩ := pairs A (hD.pos hA)
  exact (hf i).2 (hi.mono (hAf (i + 1)))

theorem sequence_of_frequent_pairs {L : Type v} {c : PairColoring α L} {i : L} {A : Set α}
    (hA : P A) (h : ∀ U ⊆ A, P U → ContainsPair I P c i U) :
    ∃ B : ℕ → Set α, (∀ n, P (B n)) ∧ ∀ n m, n < m → FreqOn I P c i (B n) (B m) := by
  classical
  let V := {U : Set α // U ⊆ A ∧ P U}
  have hstep (U : V) : ∃ (T : V) (B : Set α), P B ∧ B ⊆ U.1 ∧ T.1 ⊆ U.1 ∧
      FreqOn I P c i B T.1 := by
    obtain ⟨B, T, hB, hT, hBU, hTU, hBT⟩ := h U.1 U.2.1 U.2.2
    exact ⟨⟨T, hTU.trans U.2.1, hT⟩, B, hB, hBU, hTU, hBT⟩
  choose T B hB hBU hTU hBT using hstep
  let r : ℕ → V := Nat.rec ⟨A, Set.Subset.rfl, hA⟩ (fun _ U => T U)
  have hanti : Antitone (fun n => (r n).1) := antitone_nat_of_succ_le fun n => hTU (r n)
  refine ⟨fun n => B (r n), fun n => hB (r n), ?_⟩
  intro n m hnm
  intro D hD hsub
  exact hBT (r n) D hD ((hsub.trans (hBU (r m))).trans (hanti hnm))

/-- The frequent sequence argument of Lemmas 4.2 and 5.5 with internal positive tests. -/
theorem exists_frequentSeqOn (I : Ideal α) (P : Set α → Prop) (c : PairColoring α)
    (hc : I.CountablyComplete) (hs : ∀ x : α, I.Null {x})
    (hpos : ∀ {A}, P A → I.Pos A) (h₀ : P Set.univ)
    (hex : ∀ n C D, P C → P D → let E := {z | z ∈ C ∧ I.Null (neighbors c n z ∩ D)}
      I.Pos E → P E) (hd : ∃ 𝒟, DenseOn P 𝒟) :
    ∃ (i : ℕ) (B : ℕ → Set α), (∀ n, P (B n)) ∧
      ∀ n m, n < m → FreqOn I P c i (B n) (B m) := by
  obtain ⟨𝒟, hD⟩ := hd
  obtain ⟨i, A, hA, h⟩ := exists_color_of_frequent_pairs (c := c) h₀ hD
    (exists_frequent_pair hc hs hpos hex hD)
  exact ⟨i, sequence_of_frequent_pairs hA h⟩

/-- Lemma 4.2. A frequent sequence in one color. -/
theorem exists_frequentSeq {I : Ideal α} (hc : I.CountablyComplete)
    (hs : ∀ x : α, I.Null {x}) (hd : I.ClosedDense) (c : PairColoring α) :
    ∃ i B, FrequentSeq I c i B := by
  obtain ⟨𝒟, hD⟩ := hd
  obtain ⟨i, B, hp, hf⟩ := exists_frequentSeqOn I I.Pos c hc hs (fun h => h) I.proper
    (fun _ _ _ _ _ h => h) ⟨𝒟, hD.pos, hD.dense, hD.closed⟩
  exact ⟨i, B, hp, hf⟩

end Extraction
