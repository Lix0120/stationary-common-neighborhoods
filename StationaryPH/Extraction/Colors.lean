import StationaryPH.Extraction
import StationaryPH.Descent.Distributive

namespace Extraction
open Set Cardinal
universe u v
variable {α : Type u} {L : Type u} {μ κ : Cardinal.{u}} {I : Ideal α} {𝒟 : Set (Set α)}

private theorem closedBelow_subtype {P : Type v} [Preorder P] {D : Set P} (hD : ClosedBelow μ D) :
    ClosedBelow μ (univ : Set D) := by
  intro δ hz hδ f hf _
  obtain ⟨d,hd,hl⟩ := hD δ hz hδ (fun i => (f i).1) (fun _ _ h => hf h) (fun i => (f i).2)
  exact ⟨⟨d,hd⟩,trivial,hl⟩

private theorem closedBelow_square {P : Type v} [Preorder P] (h : ClosedBelow μ (univ : Set P)) :
    ClosedBelow μ (univ : Set (P × P)) := by
  intro δ hz hδ f hf _
  obtain ⟨a,_,ha⟩ := h δ hz hδ (fun i => (f i).1) (fun _ _ hij => (hf hij).1) (fun _ => trivial)
  obtain ⟨b,_,hb⟩ := h δ hz hδ (fun i => (f i).2) (fun _ _ hij => (hf hij).2) (fun _ => trivial)
  exact ⟨(a,b),trivial,fun i => ⟨ha i,hb i⟩⟩

/-- The two decreasing families in the first recursion of §4.1. -/
private theorem exists_pair_of_closedBelow (c : PairColoring α L) (hs : ∀ x : α, I.Null {x})
    (hc : I.Complete κ) (hμ : μ ≤ κ) (hL : #L < μ)
    (hp : ∀ d ∈ 𝒟, I.Pos d) (hd : ∀ U, I.Pos U → ∃ d ∈ 𝒟, d ⊆ U)
    (hl : ClosedBelow μ 𝒟) (A : Set α) (hA : I.Pos A) :
    ∃ i, ContainsPair I I.Pos c i A := by
  classical
  obtain ⟨a,ha,haA⟩ := hd A hA
  let p : 𝒟 := ⟨a,ha⟩
  let Q := Iic p
  let s (q : Q) : Set α := q.1.1
  let D (i : L) := {q : Q × Q | ∀ x ∈ s q.1, I.Null (neighbors c i x ∩ s q.2)}
  have low (i : L) : IsLowerSet (D i) := fun q r h hr x hx =>
    I.subset (inter_subset_inter_right _ h.2) (hr x (h.1 hx))
  by_contra! none
  have dense (i : L) (q : Q × Q) : ∃ r ≤ q, r ∈ D i := by
    have fail : ¬ FreqOn I I.Pos c i (s q.1) (s q.2) := fun e =>
      none i ⟨_,_,hp _ q.1.1.2,hp _ q.2.1.2,q.1.2.trans haA,q.2.2.trans haA,e⟩
    unfold FreqOn at fail
    push_neg at fail
    obtain ⟨T,hT,hTq,hE⟩ := fail
    obtain ⟨b,hb,hbT⟩ := hd T hT
    obtain ⟨d,hd',hdE⟩ := hd _ hE
    have hdq : d ⊆ s q.1 := fun x hx => (hdE hx).1
    have hbq := hbT.trans hTq
    exact ⟨(⟨⟨d,hd'⟩,hdq.trans q.1.2⟩,⟨⟨b,hb⟩,hbq.trans q.2.2⟩),⟨hdq,hbq⟩,
      fun x hx => I.subset (inter_subset_inter_right _ hbT) (hdE hx).2⟩
  let q₀ : Q := ⟨p,show p ≤ p from le_rfl⟩
  obtain ⟨q,_,hq⟩ := Descent.distributive_of_closed
    (closedBelow_square (Descent.closedBelow_cone p (closedBelow_subtype hl))) L hL D low dense (q₀,q₀)
  have hC : I.Pos (s q.1) := hp _ q.1.1.2
  obtain ⟨x,hx⟩ : (s q.1).Nonempty :=
    nonempty_iff_ne_empty.2 (fun e => hC (e.symm ▸ I.empty))
  apply hp _ q.2.1.2
  apply I.subset _ (I.union (hs x) (hc L (hL.trans_le hμ) _ (fun i => hq i x hx)))
  intro y hy
  by_cases he : x = y
  · exact Or.inl (mem_singleton_iff.2 he.symm)
  · let t : {t : Sym2 α // ¬ t.IsDiag} := ⟨Sym2.mk (x,y),fun e => he (Sym2.mk_isDiag_iff.1 e)⟩
    exact Or.inr (mem_iUnion.2 ⟨c t,⟨he,rfl⟩,hy⟩)

/-- Lemma 4.2 for fewer than μ colors and a <μ-closed dense family.
The frequent sequence has length ω. -/
theorem frequentSeq_of_closedBelow (c : PairColoring α L) (hs : ∀ x : α, I.Null {x})
    (hc : I.Complete κ) (hμ : μ ≤ κ) (hL : #L < μ)
    (hp : ∀ d ∈ 𝒟, I.Pos d) (hd : ∀ U, I.Pos U → ∃ d ∈ 𝒟, d ⊆ U)
    (hl : ClosedBelow μ 𝒟) : ∃ i B, FrequentSeq I c i B := by
  classical
  have H : ∃ (i : L) (A : Set α), I.Pos A ∧ ∀ U ⊆ A, I.Pos U → ContainsPair I I.Pos c i U := by
    by_contra! none
    let D (i : L) := {q : 𝒟 | ¬ ContainsPair I I.Pos c i q.1}
    have low (i : L) : IsLowerSet (D i) := fun q r h hr pair => hr (pair.mono h)
    have dense (i : L) (q : 𝒟) : ∃ r ≤ q, r ∈ D i := by
      obtain ⟨U,hUq,hU,hn⟩ := none i q.1 (hp _ q.2)
      obtain ⟨d,hd',hdU⟩ := hd U hU
      exact ⟨⟨d,hd'⟩,hdU.trans hUq,fun h => hn (h.mono hdU)⟩
    obtain ⟨a,ha,_⟩ := hd _ I.proper
    obtain ⟨q,_,hq⟩ := Descent.distributive_of_closed (closedBelow_subtype hl) L hL D low dense ⟨a,ha⟩
    obtain ⟨i,h⟩ := exists_pair_of_closedBelow c hs hc hμ hL hp hd hl q.1 (hp _ q.2)
    exact hq i h
  obtain ⟨i,A,hA,h⟩ := H
  obtain ⟨B,hB,hh⟩ := sequence_of_frequent_pairs hA h
  exact ⟨i,B,hB,hh⟩

/-- The λ-color conclusion at the end of §4, with the same witnesses in the normal case. -/
theorem common_neighbors_of_closedBelow (hu : ℵ₀ < κ) {I : Ideal κ.ord.toType}
    {𝒟 : Set (Set κ.ord.toType)} (hI : I.Uniform κ) (hc : I.Complete κ)
    (hμ : μ ≤ κ) (hL : #L < μ) (hp : ∀ d ∈ 𝒟, I.Pos d)
    (hd : ∀ U, I.Pos U → ∃ d ∈ 𝒟, d ⊆ U) (hl : ClosedBelow μ 𝒟)
    (c : PairColoring κ.ord.toType L) :
    ∃ (i : L) (X : Set κ.ord.toType), ∀ F : Finset κ.ord.toType, ↑F ⊆ X →
      #(gamma c i X F) = κ ∧ (I.Normal → I.Pos (gamma c i X F)) := by
  obtain ⟨i,B,hB⟩ := frequentSeq_of_closedBelow c (singleton_null_of_uniform hu hI) hc hμ hL hp hd hl
  by_cases hn : I.Normal
  · obtain ⟨X,_,_,hX⟩ := normal_extraction hu hI hc hn hB
    refine ⟨i,X,fun F hF => ⟨le_antisymm ((mk_set_le _).trans_eq (mk_ord_toType κ)) ?_,fun _ => hX F hF⟩⟩
    exact le_of_not_gt (fun h => hX F hF (hI _ h))
  · obtain ⟨X,_,hX⟩ := extract_of_frequentSeq hu hI hc hB
    exact ⟨i,X,fun F hF => ⟨hX F hF,fun n => (hn n).elim⟩⟩

end Extraction
