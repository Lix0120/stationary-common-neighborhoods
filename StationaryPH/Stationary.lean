import StationaryPH.Extraction.Cardinal
import Mathlib.Data.Finset.Max

namespace Extraction

open Set Cardinal
universe u v
variable {α : Type u} {κ : Cardinal.{u}}

/-- A club contains its accumulation points from below and is unbounded. -/
structure IsClub [LinearOrder α] (C : Set α) : Prop where
  closed : ∀ d, (∃ a, a < d) → (∀ a < d, ∃ b ∈ C, a < b ∧ b < d) → d ∈ C
  unbounded : ∀ a, ∃ b ∈ C, a < b

/-- A stationary set meets every club. -/
def Stationary [LinearOrder α] (S : Set α) := ∀ C, IsClub C → (S ∩ C).Nonempty

theorem exists_strict_bound (hκ : κ.IsRegular) {s : Set κ.ord.toType} (hs : #s < κ) :
    ∃ b, ∀ a ∈ s, a < b := by
  by_contra! h
  have hcof := Order.cof_le (· ≤ ·) h
  rw [← Ordinal.cof_eq_cof_toType, hκ.cof_eq] at hcof
  exact (not_le_of_gt hs) hcof

theorem IsClub.Ioi [LinearOrder α] [NoMaxOrder α] (x : α) : IsClub (Set.Ioi x) where
  closed d h₀ hd := by
    obtain ⟨a, ha⟩ := h₀
    obtain ⟨b, hxb, _, hbd⟩ := hd a ha
    exact hxb.trans hbd
  unbounded a := by
    obtain ⟨b, hb⟩ := exists_gt (max x a)
    exact ⟨b, (le_max_left _ _).trans_lt hb, (le_max_right _ _).trans_lt hb⟩

theorem Stationary.unbounded {S : Set κ.ord.toType} (hS : Stationary S)
    (hu : ℵ₀ < κ) (x : κ.ord.toType) : ∃ y ∈ S, x < y := by
  letI := Cardinal.noMaxOrder hu.le
  obtain ⟨y, hy, hxy⟩ := hS _ (IsClub.Ioi x)
  exact ⟨y, hy, hxy⟩

theorem Stationary.cardinal {S : Set κ.ord.toType} (hS : Stationary S)
    (hκ : κ.IsRegular) (hu : ℵ₀ < κ) : #S = κ := by
  apply le_antisymm ((mk_set_le _).trans_eq (mk_ord_toType _))
  apply le_trans (b := @Order.cof κ.ord.toType (· ≤ ·))
  · rw [← Ordinal.cof_eq_cof_toType, hκ.cof_eq]
  exact Order.cof_le _ fun a => by
    obtain ⟨y, hy, hay⟩ := hS.unbounded hu a
    exact ⟨y, hy, hay.le⟩

/-- The points closed under a map from κ to κ. -/
def closurePoints [LinearOrder α] (f : α → α) : Set α := {d | ∀ x < d, f x < d}

theorem isClub_closurePoints (hκ : κ.IsRegular) (hu : ℵ₀ < κ)
    (f : κ.ord.toType → κ.ord.toType) : IsClub (closurePoints f) := by
  classical
  constructor
  · intro d _ hd x hx
    obtain ⟨b, hb, hxb, hbd⟩ := hd x hx
    exact (hb x hxb).trans hbd
  · intro a
    let K := κ.ord.toType
    have bound (b : K) : ∃ q, b < q ∧ ∀ x ≤ b, f x < q := by
      have hb : #(insert b (f '' Iic b) : Set K) < κ := by
        apply lt_of_le_of_lt (show #(insert b (f '' Iic b) : Set K) ≤ #({b} : Set K) + #(f '' Iic b) by
          rw [Set.insert_eq]; exact mk_union_le _ _)
        apply add_lt_of_lt hu.le
        · simpa using one_lt_aleph0.trans hu
        · exact mk_image_le.trans_lt (mk_Iic_lt hu b)
      obtain ⟨q, hq⟩ := exists_strict_bound hκ hb
      exact ⟨q, hq b (mem_insert _ _), fun x hx => hq _ (Or.inr ⟨x, hx, rfl⟩)⟩
    choose g hg hg' using bound
    let v : ℕ → K := Nat.rec a fun _ b => g b
    have hs (n : ℕ) : v n < v (n+1) := hg (v n)
    have hc : #(range v) < κ := by
      haveI := (Set.countable_range v).to_subtype
      have : #(range v) ≤ ℵ₀ := mk_le_aleph0
      exact this.trans_lt hu
    obtain ⟨q, hq⟩ := exists_strict_bound hκ hc
    let U := upperBounds (range v)
    have hU : U.Nonempty := ⟨q, fun x hx => (hq x hx).le⟩
    let d := wellFounded_lt.min U hU
    have h₁ : d ∈ U := WellFounded.min_mem _ _ _
    have h₂ : ∀ x ∈ U, d ≤ x := fun x hx => le_of_not_gt (WellFounded.not_lt_min _ U hU hx)
    have sup (x : K) (hx : x < d) : ∃ n, x < v n := by
      by_contra hn
      apply (not_le_of_gt hx) (h₂ x _)
      rintro y ⟨n, rfl⟩
      exact le_of_not_gt (fun hn' => hn ⟨n, hn'⟩)
    have hv (n : ℕ) : v n ≤ d := h₁ (mem_range_self _)
    refine ⟨d, fun x hx => ?_, (hs 0).trans_le (hv 1)⟩
    obtain ⟨n, hn⟩ := sup x hx
    exact (hg' (v n) x hn.le).trans_le (hv (n+1))

/-- The ordinals closed under a function on finite subsets. -/
def finiteClosurePoints (q : Finset κ.ord.toType → κ.ord.toType) : Set κ.ord.toType :=
  {β | ∀ F, (∀ x ∈ F, x < β) → q F < β}

/-- The club of closure points of the finite-subset coding in Theorem 4.4. -/
theorem isClub_finiteClosurePoints (hκ : κ.IsRegular) (hu : ℵ₀ < κ)
    (q : Finset κ.ord.toType → κ.ord.toType) : IsClub (finiteClosurePoints q) := by
  constructor
  · intro d h₀ hlim F hF
    rcases F.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨a, ha⟩ := h₀
      obtain ⟨b, hb, _, hbd⟩ := hlim a ha
      exact (hb ∅ (by simp)).trans hbd
    · obtain ⟨b, hb, hmax, hbd⟩ := hlim (F.max' hne) (hF _ (F.max'_mem hne))
      exact (hb F (fun x hx => (Finset.le_max' F x hx).trans_lt hmax)).trans hbd
  · let K := κ.ord.toType
    have bound (a : K) : ∃ b, ∀ F : Finset K, (∀ x ∈ F, x ≤ a) → q F < b := by
      let f (t : Finset (Iic a)) := q (t.map (Function.Embedding.subtype _))
      obtain ⟨b, hb⟩ := exists_strict_bound hκ (mk_range_le (f := f) |>.trans_lt
        (mk_finset_lt hu (mk_Iic_lt hu a)))
      refine ⟨b, fun F hF => hb _ ⟨F.subtype (· ≤ a), ?_⟩⟩
      exact congrArg q (Finset.subtype_map_of_mem hF)
    choose f hf using bound
    intro a
    obtain ⟨b, hb, hlt⟩ := (isClub_closurePoints hκ hu f).unbounded (max a (q ∅))
    refine ⟨b, ?_, (le_max_left _ _).trans_lt hlt⟩
    intro F hF
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact (le_max_right _ _).trans_lt hlt
    · exact (hf (F.max' hne) F (Finset.le_max' F)).trans (hb _ (hF _ (F.max'_mem hne)))

/-- A normal uniform ideal contains every nonstationary subset of κ. -/
theorem Ideal.null_of_nonstationary {I : Ideal κ.ord.toType} (hu : ℵ₀ < κ)
    (hI : I.Uniform κ) (hn : I.Normal) (S : Set κ.ord.toType) (hs : ¬ Stationary S) : I.Null S := by
  classical
  unfold Stationary at hs
  push_neg at hs
  obtain ⟨C,hC,dis⟩ := hs
  choose f hf hlt using hC.unbounded
  haveI : Nonempty κ.ord.toType := Ordinal.toType_nonempty_iff_ne_zero.2
    (mt Cardinal.ord_eq_zero.1 (aleph0_pos.trans hu).ne')
  let a := Classical.arbitrary κ.ord.toType
  have h := hn (fun j => Iic (f j)) (fun j => hI _ (mk_Iic_lt hu _))
  apply I.subset _ (I.union (hI (Iic a) (mk_Iic_lt hu a)) h)
  intro x hx
  by_contra! hbad
  have hax : a < x := lt_of_not_ge (fun hh => hbad (Or.inl hh))
  have hCx : x ∈ C := hC.closed x ⟨a,hax⟩ (fun j hj => ⟨f j,hf j,hlt j,
    lt_of_not_ge (fun hh => hbad (Or.inr ⟨j,hj,hh⟩))⟩)
  have he : x ∈ S ∩ C := ⟨hx,hCx⟩
  rw [dis] at he
  exact he

theorem IsClub.inter {C D : Set κ.ord.toType} (hC : IsClub C) (hD : IsClub D)
    (hκ : κ.IsRegular) (hu : ℵ₀ < κ) : IsClub (C ∩ D) := by
  constructor
  · intro d hd H
    constructor
    · apply hC.closed d hd
      intro a ha
      obtain ⟨b, hb, h⟩ := H a ha
      exact ⟨b, hb.1, h⟩
    · apply hD.closed d hd
      intro a ha
      obtain ⟨b, hb, h⟩ := H a ha
      exact ⟨b, hb.2, h⟩
  · choose f hf hlt using hC.unbounded
    choose g hg hlt' using hD.unbounded
    intro a
    obtain ⟨d, hd, had⟩ := (isClub_closurePoints hκ hu (fun x => max (f x) (g x))).unbounded a
    refine ⟨d, ⟨hC.closed d ⟨a, had⟩ ?_, hD.closed d ⟨a, had⟩ ?_⟩, had⟩
    · exact fun x hx => ⟨f x, hf x, hlt x, (le_max_left _ _).trans_lt (hd _ hx)⟩
    · exact fun x hx => ⟨g x, hg x, hlt' x, (le_max_right _ _).trans_lt (hd _ hx)⟩

/-- The nonstationary ideal on a regular uncountable cardinal. -/
def nonstationaryIdeal (hκ : κ.IsRegular) (hu : ℵ₀ < κ) : Ideal κ.ord.toType where
  Null S := ¬ Stationary S
  empty := by
    letI := Cardinal.noMaxOrder hu.le
    haveI : Infinite κ.ord.toType := infinite_iff.mpr (by simpa using hu.le)
    intro h
    obtain ⟨_, h', _⟩ := h _ (IsClub.Ioi (Classical.arbitrary κ.ord.toType))
    exact h'
  subset hs ht h := ht fun C hC => by
    obtain ⟨x, hx, hxC⟩ := h C hC
    exact ⟨x, hs hx, hxC⟩
  union := by
    classical
    intro A B hA hB hAB
    unfold Stationary at hA hB
    push_neg at hA hB
    obtain ⟨C, hC, hAC⟩ := hA
    obtain ⟨D, hD, hBD⟩ := hB
    obtain ⟨x, hx, hxC, hxD⟩ := hAB _ (hC.inter hD hκ hu)
    rcases hx with hx | hx
    · exact (hAC ▸ (show x ∈ A ∩ C from ⟨hx, hxC⟩) : x ∈ (∅ : Set _))
    · exact (hBD ▸ (show x ∈ B ∩ D from ⟨hx, hxD⟩) : x ∈ (∅ : Set _))
  proper := by
    intro h
    apply h
    intro C hC
    haveI : Infinite κ.ord.toType := infinite_iff.mpr (by simpa using hu.le)
    obtain ⟨y, hy, _⟩ := hC.unbounded (Classical.arbitrary κ.ord.toType)
    exact ⟨y, mem_univ _, hy⟩

/-- Condition (1.1) for all sets of vertices of size < κ, also for the empty set. -/
def StationaryPattern {L : Type v} (c : PairColoring κ.ord.toType L) (i : L)
    (B : Set κ.ord.toType) : Prop :=
  ∀ F : Set κ.ord.toType, F ⊆ B → #F < κ →
    Stationary {z | z ∈ B ∧ ∀ x ∈ F, Stationary (gamma c i B {x,z})}

/-- An intersection of fewer than κ clubs is club. -/
theorem isClub_iInter (hκ : κ.IsRegular) (hu : ℵ₀ < κ) {J : Type u} (hJ : #J < κ)
    {C : J → Set κ.ord.toType} (hC : ∀ j, IsClub (C j)) : IsClub (⋂ j, C j) := by
  classical
  constructor
  · intro d h₀ hd
    apply mem_iInter.mpr
    intro j
    apply (hC j).closed d h₀
    intro x hx
    obtain ⟨b, hb, hxb⟩ := hd x hx
    exact ⟨b, mem_iInter.mp hb j, hxb⟩
  · choose f hf hlt using fun x j => (hC j).unbounded x
    have bound (x : κ.ord.toType) : ∃ b, ∀ j, f x j < b := by
      obtain ⟨b, hb⟩ := exists_strict_bound hκ (mk_range_le.trans_lt hJ : #(range (f x)) < κ)
      exact ⟨b, fun j => hb _ (mem_range_self j)⟩
    choose g hg using bound
    intro a
    obtain ⟨d, hd, had⟩ := (isClub_closurePoints hκ hu g).unbounded a
    refine ⟨d, mem_iInter.mpr (fun j => (hC j).closed d ⟨a, had⟩ ?_), had⟩
    exact fun x hx => ⟨f x j, hf x j, hlt x j, (hg x j).trans (hd x hx)⟩

/-- The diagonal intersection of a κ-sequence of clubs is club. -/
theorem isClub_diagonal (hκ : κ.IsRegular) (hu : ℵ₀ < κ)
    {C : κ.ord.toType → Set κ.ord.toType} (hC : ∀ j, IsClub (C j)) :
    IsClub {d | ∀ j < d, d ∈ C j} := by
  classical
  constructor
  · intro d h₀ hd j hj
    apply (hC j).closed d h₀
    intro x hx
    obtain ⟨b, hb, hl, hr⟩ := hd (max j x) (max_lt hj hx)
    exact ⟨b, hb j ((le_max_left _ _).trans_lt hl), (le_max_right _ _).trans_lt hl, hr⟩
  · choose f hf hlt using fun x j => (hC j).unbounded x
    have bound (x : κ.ord.toType) : ∃ b, ∀ j ≤ x, f x j < b := by
      obtain ⟨b, hb⟩ := exists_strict_bound hκ
        (mk_image_le.trans_lt (mk_Iic_lt hu x) : #(f x '' Iic x) < κ)
      exact ⟨b, fun j hj => hb _ ⟨j, hj, rfl⟩⟩
    choose g hg using bound
    intro a
    obtain ⟨d, hd, had⟩ := (isClub_closurePoints hκ hu g).unbounded a
    refine ⟨d, fun j hj => (hC j).closed d ⟨a, had⟩ ?_, had⟩
    intro x hx
    let t := max j x
    have htd : t < d := max_lt hj hx
    exact ⟨f t j, hf t j, (le_max_right _ _).trans_lt (hlt t j),
      (hg t j (le_max_left _ _)).trans (hd t htd)⟩

private theorem exists_disjoint_club {S : Set κ.ord.toType} (hn : ¬ Stationary S) :
    ∃ C, IsClub C ∧ Disjoint S C := by
  classical
  unfold Stationary at hn
  push_neg at hn
  obtain ⟨C, hC, h⟩ := hn
  exact ⟨C, hC, Set.disjoint_iff_inter_eq_empty.mpr h⟩

theorem nonstationary_uniform (hκ : κ.IsRegular) (hu : ℵ₀ < κ) :
    (nonstationaryIdeal hκ hu).Uniform κ := by
  intro A hA hstat
  exact hA.ne (hstat.cardinal hκ hu)

theorem nonstationary_complete (hκ : κ.IsRegular) (hu : ℵ₀ < κ) :
    (nonstationaryIdeal hκ hu).Complete κ := by
  intro J hJ A hA hstat
  choose C hC hd using fun j => exists_disjoint_club (hA j)
  obtain ⟨x, hx, hxC⟩ := hstat _ (isClub_iInter hκ hu hJ hC)
  obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
  exact Set.disjoint_left.mp (hd j) hxj (mem_iInter.mp hxC j)

theorem nonstationary_normal (hκ : κ.IsRegular) (hu : ℵ₀ < κ) :
    (nonstationaryIdeal hκ hu).Normal := by
  intro A hA hstat
  choose C hC hd using fun j => exists_disjoint_club (hA j)
  obtain ⟨x, ⟨j, hj, hxj⟩, hxC⟩ := hstat _ (isClub_diagonal hκ hu hC)
  exact Set.disjoint_left.mp (hd j) hxj (hxC j hj)

end Extraction
