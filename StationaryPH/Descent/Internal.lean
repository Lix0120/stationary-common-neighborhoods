import StationaryPH.Descent.Closed
import StationaryPH.Stationary

namespace Descent

open Set Cardinal Extraction
universe u
variable {κ Λ : Cardinal.{u}} {P : Type u} [Preorder P]

/-- The intersection of the neighborhoods prescribed by a set of vertex-color pairs. -/
def constraints {K C : Type u} (c : PairColoring K C) (t : Set (K × C)) : Set K :=
  {z | ∀ a ∈ t, z ∈ neighbors c a.2 a.1}

/-- A condition forces the displayed color to meet every ground club in every
small extension of the constraints on the named function. -/
def GoodColor (f : P → κ.ord.toType → Λ.ord.toType → Prop)
    (c : PairColoring κ.ord.toType Λ.ord.toType) (p : P) (i : Λ.ord.toType) : Prop :=
  ∀ q ≤ p, ∀ t : Set (κ.ord.toType × Λ.ord.toType), #t ≤ Λ →
    (∀ a ∈ t, f q a.1 a.2) → ∀ C, IsClub C →
    ∃ r ≤ q, ∃ z ∈ C, z ∈ constraints c t ∧ f r z i

theorem GoodColor.mono {f : P → κ.ord.toType → Λ.ord.toType → Prop}
    {c : PairColoring κ.ord.toType Λ.ord.toType} {p q : P} {i : Λ.ord.toType}
    (h : GoodColor f c p i) (hq : q ≤ p) : GoodColor f c q i :=
  fun r hr => h r (hr.trans hq)

/-- Membership of a ground ordinal in the name for the i-th good color class. -/
def goodClass (f : P → κ.ord.toType → Λ.ord.toType → Prop)
    (c : PairColoring κ.ord.toType Λ.ord.toType) (p : P) (i : Λ.ord.toType)
    (x : κ.ord.toType) := GoodColor f c p i ∧ f p x i

theorem goodClass_mono {f : P → κ.ord.toType → Λ.ord.toType → Prop}
    {c : PairColoring κ.ord.toType Λ.ord.toType} (hm : ∀ {p q}, q ≤ p → ∀ {x i}, f p x i → f q x i)
    {p q : P} (hq : q ≤ p) {i x} (h : goodClass f c p i x) : goodClass f c q i x :=
  ⟨h.1.mono hq, hm hq h.2⟩

/-- Goodness holds at p whenever conditions forcing goodness are dense below p. -/
theorem GoodColor.of_dense {f : P → κ.ord.toType → Λ.ord.toType → Prop}
    {c : PairColoring κ.ord.toType Λ.ord.toType} {p : P} {i : Λ.ord.toType}
    (hm : ∀ {p q}, q ≤ p → ∀ {x i}, f p x i → f q x i)
    (hd : ∀ q ≤ p, ∃ r ≤ q, GoodColor f c r i) : GoodColor f c p i := by
  intro q hq t ht hf C hC
  obtain ⟨r,hr,hg⟩ := hd q hq
  obtain ⟨s,hs,z,hz,hR,hf⟩ := hg r le_rfl t ht (fun a ha => hm hr (hf a ha)) C hC
  exact ⟨s,hs.trans hr,z,hz,hR,hf⟩

/-- For regular forcing predicates the good color classes are regular forcing predicates. -/
theorem goodClass_of_dense {f : P → κ.ord.toType → Λ.ord.toType → Prop}
    {c : PairColoring κ.ord.toType Λ.ord.toType} {p : P} {i x}
    (hm : ∀ {p q}, q ≤ p → ∀ {x i}, f p x i → f q x i)
    (hf : ∀ p x i, (∀ q ≤ p, ∃ r ≤ q, f r x i) → f p x i)
    (hd : ∀ q ≤ p, ∃ r ≤ q, goodClass f c r i x) : goodClass f c p i x :=
  ⟨GoodColor.of_dense hm (fun q hq => by
    obtain ⟨r,hr,h⟩ := hd q hq
    exact ⟨r,hr,h.1⟩), hf p x i (fun q hq => by
    obtain ⟨r,hr,h⟩ := hd q hq
    exact ⟨r,hr,h.2⟩)⟩

/-- A common refinement for Λ dense sets, with a witness in each set. -/
theorem simultaneous_refinement [Nonempty P]
    (hc : ClosedBelow (Order.succ Λ) (univ : Set P))
    (d : Λ.ord.toType → P → Prop) (hd : ∀ i p, ∃ q ≤ p, d i q) :
    ∃ p : P, ∀ i, ∃ q, p ≤ q ∧ d i q := by
  classical
  let J := Λ.ord.toType
  let lb {i : J} (b : Iio i → P) :=
    if h : ∃ p, ∀ j, p ≤ b j then h.choose else Classical.arbitrary P
  let s : J → P := wellFounded_lt.fix fun i prev =>
    (hd i (lb (fun j : Iio i => prev j.1 j.2))).choose
  have hs (i : J) : s i ≤ lb (fun j : Iio i => s j.1) ∧ d i (s i) := by
    rw [show s i = (hd i (lb (fun j : Iio i => s j.1))).choose from WellFounded.fix_eq _ _ _]
    exact (hd i _).choose_spec
  have hanti (i : J) : ∀ j < i, s i ≤ s j := by
    induction i using (wellFounded_lt (α := J)).induction with
    | h i ih =>
      have ha : Antitone (fun j : Iio i => s j.1) := by
        intro j k hjk
        rcases lt_or_eq_of_le hjk with hj | rfl
        · exact ih k.1 k.2 j.1 hj
        · rfl
      have h := lower_of_closed hc (mk_Iio_ord_toType i).le _ ha
      have hle := (hs i).1
      dsimp only [lb] at hle
      rw [dif_pos h] at hle
      exact fun j hj => hle.trans (h.choose_spec ⟨j,hj⟩)
  have ha : Antitone s := by
    intro i j hij
    rcases lt_or_eq_of_le hij with h | rfl
    · exact hanti j i h
    · rfl
  obtain ⟨p,hp⟩ := lower_of_closed hc (show #J ≤ Λ by simp [J]) _ ha
  exact ⟨p, fun i => ⟨s i,hp i,(hs i).2⟩⟩

/-- The pair and club assertion (2.2) for the names of the good color classes. -/
theorem goodClass_common_neighbor (hΛ : ℵ₀ ≤ Λ)
    {f : P → κ.ord.toType → Λ.ord.toType → Prop} {c : PairColoring κ.ord.toType Λ.ord.toType}
    {p : P} {i x y} (hx : goodClass f c p i x) (hy : goodClass f c p i y)
    (C : Set κ.ord.toType) (hC : IsClub C) :
    ∃ q ≤ p, ∃ z ∈ C, goodClass f c q i z ∧ z ∈ neighbors c i x ∧ z ∈ neighbors c i y := by
  let t : Set (κ.ord.toType × Λ.ord.toType) := {(x,i),(y,i)}
  have ht : #t ≤ Λ := by
    exact ((Set.finite_singleton (y,i)).insert (x,i)).lt_aleph0.le.trans hΛ
  have hf : ∀ a ∈ t, f p a.1 a.2 := by
    intro a ha
    rcases (show a = (x,i) ∨ a = (y,i) from ha) with rfl | rfl
    · exact hx.2
    · exact hy.2
  obtain ⟨q,hq,z,hz,hr,hf⟩ := hx.1 p le_rfl t ht hf C hC
  exact ⟨q,hq,z,hz,⟨hx.1.mono hq,hf⟩, hr (x,i) (Or.inl rfl),hr (y,i) (Or.inr rfl)⟩

/-- Lemma 2.3 in condition form. Each vertex of a stationary ground set is
densely forced into one of the good color classes below the common condition. -/
theorem internal_stationary_cover [Nonempty P] (hκ : κ.IsRegular) (hΛ : ℵ₀ ≤ Λ) (hsmall : Λ < κ)
    (hclosed : ClosedBelow (Order.succ Λ) (univ : Set P))
    (c : PairColoring κ.ord.toType Λ.ord.toType) (f : P → κ.ord.toType → Λ.ord.toType → Prop)
    (hm : ∀ {p q}, q ≤ p → ∀ {x i}, f p x i → f q x i)
    (htotal : ∀ p x, ∃ q ≤ p, ∃ i, f q x i)
    (hstat : ∀ p (s : Set (κ.ord.toType × Λ.ord.toType)), #s ≤ Λ →
      (∀ a ∈ s, f p a.1 a.2) → Stationary (constraints c s)) :
    ∃ (p : P) (A : Set κ.ord.toType), Stationary A ∧
      (∀ q ≤ p, ∀ x ∈ A, ∃ r ≤ q, ∃ i, goodClass f c r i x) ∧
      ∀ q ≤ p, ∀ i x y, x ≠ y → goodClass f c q i x → goodClass f c q i y →
        ∀ C, IsClub C → ∃ r ≤ q, ∃ z ∈ C, goodClass f c r i z ∧
          z ∈ neighbors c i x ∧ z ∈ neighbors c i y := by
  classical
  let K := κ.ord.toType
  let J := Λ.ord.toType
  have hu := hΛ.trans_lt hsmall
  letI := Cardinal.noMaxOrder hu.le
  have huniv : IsClub (univ : Set K) :=
    ⟨fun _ _ _ => trivial, fun a => (exists_gt a).imp (fun _ h => ⟨trivial,h⟩)⟩
  let d (i : J) (q : P) := ∃ (t : Set (K × J)) (C : Set K), #t ≤ Λ ∧
    (∀ a ∈ t, f q a.1 a.2) ∧ IsClub C ∧
    (GoodColor f c q i ∨ ∀ r ≤ q, ∀ x ∈ C, x ∈ constraints c t → ¬ f r x i)
  have hd (i : J) (p : P) : ∃ q ≤ p, d i q := by
    by_cases h : GoodColor f c p i
    · exact ⟨p,le_rfl,∅,univ,by simp,by simp,huniv,Or.inl h⟩
    · unfold GoodColor at h
      push_neg at h
      obtain ⟨q,hq,t,ht,hf,C,hC,hn⟩ := h
      exact ⟨q,hq,t,C,ht,hf,hC,Or.inr hn⟩
  obtain ⟨p,hp⟩ := simultaneous_refinement hclosed d hd
  choose q hq hrow using hp
  choose t C ht hf hC hcases using hrow
  let s := ⋃ i, t i
  have hs : #s ≤ Λ := calc
    #s ≤ #J * ⨆ i, #(t i) := mk_iUnion_le t
    _ ≤ Λ * Λ := mul_le_mul' (mk_ord_toType Λ).le (ciSup_le' ht)
    _ = Λ := mul_eq_self hΛ
  have hR := hstat p s hs (fun a ha => by
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    exact hm (hq i) (hf i a hi))
  have hclub := isClub_iInter hκ hu (show #J < κ by simpa [J] using hsmall) hC
  let A := constraints c s ∩ ⋂ i, C i
  have hA : Stationary A := by
    intro B hB
    obtain ⟨x,hx,hd,hb⟩ := hR _ (hclub.inter hB hκ hu)
    exact ⟨x,⟨hx,hd⟩,hb⟩
  refine ⟨p,A,hA,?_, fun _ _ _ _ _ _ hx hy => goodClass_common_neighbor hΛ hx hy⟩
  intro b hb x hx
  obtain ⟨r,hr,i,hf⟩ := htotal b x
  have hrq := (hr.trans hb).trans (hq i)
  rcases hcases i with hgood | hbad
  · exact ⟨r,hr,i,hgood.mono hrq,hf⟩
  · exact (hbad r hrq x (mem_iInter.mp hx.2 i)
      (fun a ha => hx.1 a (mem_iUnion.mpr ⟨i,ha⟩)) hf).elim

end Descent
