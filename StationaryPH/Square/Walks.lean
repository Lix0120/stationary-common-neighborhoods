import StationaryPH.Stationary

namespace Square
open Set Cardinal Extraction
universe u
variable {K : Type u} [LinearOrder K] [WellFoundedLT K]
noncomputable section

/-- A nonzero accumulation point of a set of ordinals. -/
def Acc (S : Set K) (a : K) := (∃ b, b < a) ∧ ∀ b < a, ∃ x ∈ S, b < x ∧ x < a

/-- The closed cofinal rows of a coherent C-sequence. At a successor the row contains its predecessor. -/
structure CoherentSequence (K : Type u) [LinearOrder K] where
  row : K → Set K
  below : ∀ {a b}, a ∈ row b → a < b
  cofinal : ∀ {a b}, a < b → ∃ t ∈ row b, a ≤ t
  closed : ∀ {a b}, a < b → Acc (row b) a → a ∈ row b
  coherent : ∀ {a b}, a < b → Acc (row b) a → row a = row b ∩ Iio a

/-- A club thread through a coherent sequence. -/
def IsThread (C : CoherentSequence K) (T : Set K) := IsClub T ∧ ∀ a, Acc T a → C.row a = T ∩ Iio a

/-- The principle □(κ). -/
def Principle (κ : Cardinal.{u}) := ∃ C : CoherentSequence κ.ord.toType, ¬ ∃ T, IsThread C T

namespace CoherentSequence
variable (C : CoherentSequence K)

omit [WellFoundedLT K] in
private theorem exists_step {a b : K} (h : a < b) : (C.row b ∩ Ici a).Nonempty := by
  obtain ⟨x,hx,ha⟩ := C.cofinal h; exact ⟨x,hx,ha⟩

/-- The least point of C_b greater than or equal to a. -/
def step (a b : K) (h : a < b) := wellFounded_lt.min (C.row b ∩ Ici a) (C.exists_step h)

theorem step_mem {a b : K} (h : a < b) : C.step a b h ∈ C.row b := (wellFounded_lt.min_mem (C.row b ∩ Ici a) (C.exists_step h)).1

theorem le_step {a b : K} (h : a < b) : a ≤ C.step a b h := (wellFounded_lt.min_mem (C.row b ∩ Ici a) (C.exists_step h)).2

theorem step_lt {a b : K} (h : a < b) : C.step a b h < b := C.below (C.step_mem h)

theorem step_le {a b t : K} (h : a < b) (ht : t ∈ C.row b) (ha : a ≤ t) : C.step a b h ≤ t :=
  le_of_not_gt (fun hn => (wellFounded_lt.not_lt_min (C.row b ∩ Ici a) (C.exists_step h) (show t ∈ C.row b ∩ Ici a from ⟨ht,ha⟩)) hn)

/-- The number of steps of the minimal walk from b to a, with value zero when b ≤ a. -/
def rho (a : K) : K → ℕ := wellFounded_lt.fix fun b rec =>
  if h : a < b then rec (C.step a b h) (C.step_lt h) + 1 else 0

theorem rho_of_lt {a b : K} (h : a < b) : C.rho a b = C.rho a (C.step a b h) + 1 := by
  rw [rho,WellFounded.fix_eq,dif_pos h]

@[simp] theorem rho_self (a : K) : C.rho a a = 0 := by rw [rho,WellFounded.fix_eq,dif_neg (lt_irrefl a)]

theorem step_eq_of_gap {a b ξ η : K} (hab : a < b) (hξ : ξ ≤ a) (hη : η < ξ)
    (gap : ∀ z ∈ C.row b, z < a → z ≤ η) : C.step ξ b (hξ.trans_lt hab) = C.step a b hab := by
  have h := hξ.trans_lt hab
  apply le_antisymm (C.step_le h (C.step_mem hab) (hξ.trans (C.le_step hab)))
  apply C.step_le hab (C.step_mem h)
  by_contra! hn
  exact (not_le_of_gt hη) ((C.le_step h).trans (gap _ (C.step_mem h) hn))

private def Osc (a b : K) (n : ℕ) := ∀ x ≤ a, C.rho x a ≤ C.rho x b + n ∧ C.rho x b ≤ C.rho x a + n

/-- The walk lengths to x ≤ a from a and b have bounded difference, uniformly in x. -/
theorem bounded_difference (b a : K) (hab : a ≤ b) : ∃ n, C.Osc a b n := by
  induction b using (wellFounded_lt (α := K)).induction generalizing a with | h b outer =>
    induction a using (wellFounded_lt (α := K)).induction with | h a inner =>
      rcases hab.eq_or_lt with rfl | hab
      · exact ⟨0,fun x _ => by simp⟩
      by_cases acc : Acc (C.row b) a
      · refine ⟨C.rho a b,fun x hx => ?_⟩
        rcases hx.eq_or_lt with rfl | hxa
        · simp
        have hxb := hxa.trans hab
        have eq : C.step x b hxb = C.step x a hxa := by
          have he := C.coherent hab acc
          have h₁ : C.step x a hxa ∈ C.row b := ((he ▸ C.step_mem hxa) : _ ∈ C.row b ∩ Iio a).1
          have h₂ := C.step_le hxb h₁ (C.le_step hxa)
          apply le_antisymm h₂
          exact C.step_le hxa (he.symm ▸ ⟨C.step_mem hxb,h₂.trans_lt (C.step_lt hxa)⟩) (C.le_step hxb)
        rw [C.rho_of_lt hxa,C.rho_of_lt hxb,eq]; omega
      · by_cases zero : ∃ z, z < a
        · obtain ⟨η,hη,gap⟩ : ∃ η < a, ∀ z ∈ C.row b, z < a → z ≤ η := by
            by_contra! h
            apply acc; exact ⟨zero,fun x hx => by obtain ⟨t,ht,hta,hxt⟩ := h x hx; exact ⟨t,ht,hxt,hta⟩⟩
          obtain ⟨i,hi⟩ := inner η hη (hη.trans hab).le
          obtain ⟨j,hj⟩ := outer a hab η hη.le
          obtain ⟨k,hk⟩ := outer _ (C.step_lt hab) a (C.le_step hab)
          refine ⟨i+j+k+1,fun x hx => ?_⟩
          rcases le_or_gt x η with h | h
          · have h₁ := hi x h; have h₂ := hj x h; omega
          · have h₁ := hk x hx
            rw [C.rho_of_lt (hx.trans_lt hab),C.step_eq_of_gap hab hx h gap]; omega
        · refine ⟨C.rho a b,fun x hx => ?_⟩
          obtain rfl : x = a := hx.eq_of_not_lt (fun h => zero ⟨x,h⟩)
          simp

/-- The maximum difference of the two walk lengths on the common initial segment. -/
def distance (a b : K) : ℕ := by
  classical
  exact if h : a ≤ b then Nat.find (C.bounded_difference b a h) else 0

theorem distance_spec {a b : K} (h : a ≤ b) : C.Osc a b (C.distance a b) := by
  classical
  rw [distance,dif_pos h]; exact Nat.find_spec _

theorem rho_le_distance {a b : K} (h : a ≤ b) : C.rho a b ≤ C.distance a b := by
  simpa using (C.distance_spec h a le_rfl).2

theorem distance_triangle {a b c : K} (hab : a ≤ b) (hbc : b ≤ c) : C.distance a b ≤ C.distance a c + C.distance b c := by
  classical
  rw [distance,dif_pos hab]
  apply Nat.find_min'
  intro x hx
  have h₁ := C.distance_spec (hab.trans hbc) x hx
  have h₂ := C.distance_spec hbc x (hx.trans hab)
  omega

end CoherentSequence
end
end Square
