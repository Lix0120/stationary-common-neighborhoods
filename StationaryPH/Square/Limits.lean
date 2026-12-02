import StationaryPH.Square.Walks

namespace Square
open Set Cardinal Extraction
universe u
variable {K : Type u} [LinearOrder K]

private theorem acc_mono {S T : Set K} (h : S ⊆ T) {a : K} (ha : Acc S a) : Acc T a :=
  ⟨ha.1,fun b hb => by obtain ⟨x,hx,h₁,h₂⟩ := ha.2 b hb; exact ⟨x,h hx,h₁,h₂⟩⟩

/-- The usual square principle indexed just by nonzero limit ordinals. -/
def OnLimits (κ : Cardinal.{u}) := ∃ row : κ.ord.toType → Set κ.ord.toType,
  (∀ b, Acc univ b → row b ⊆ Iio b) ∧
  (∀ b, Acc univ b → ∀ a < b, ∃ t ∈ row b, a < t) ∧
  (∀ b, Acc univ b → ∀ a < b, Acc (row b) a → a ∈ row b) ∧
  (∀ b, Acc univ b → ∀ a < b, Acc (row b) a → row a = row b ∩ Iio a) ∧
  ¬ ∃ T, IsClub T ∧ ∀ a, Acc T a → row a = T ∩ Iio a

/-- Adding the predecessor as the row at each successor gives the C-sequence formulation of □(κ). -/
theorem principle_iff_onLimits (κ : Cardinal.{u}) : Principle κ ↔ OnLimits κ := by
  classical
  constructor
  · rintro ⟨C,none⟩
    refine ⟨C.row,fun _ _ _ h => C.below h,?_,fun _ _ _ h => C.closed h,fun _ _ _ h => C.coherent h,none⟩
    intro b hb a hab
    obtain ⟨i,_,hai,hib⟩ := hb.2 a hab
    obtain ⟨t,ht,hit⟩ := C.cofinal hib
    exact ⟨t,ht,hai.trans_le hit⟩
  · rintro ⟨S,below,cofinal,closed,coherent,none⟩
    let R (b : κ.ord.toType) := if Acc univ b then S b else {x | x < b ∧ ∀ y < b, y ≤ x}
    have small {b : κ.ord.toType} (hb : ¬Acc univ b) {a : κ.ord.toType} : ¬Acc (R b) a := by
      intro h
      obtain ⟨z,hz⟩ := h.1
      obtain ⟨x,hx,_,hxa⟩ := h.2 z hz
      obtain ⟨y,hy,hxy,_⟩ := h.2 x hxa
      simp only [R,if_neg hb,mem_setOf_eq] at hx hy
      exact hxy.not_le (hx.2 y hy.1)
    have lim {a b : κ.ord.toType} (h : Acc (R b) a) : Acc univ b := by by_contra hn; exact small hn h
    let C : CoherentSequence κ.ord.toType := {
      row := R
      below := fun {a b} h => by
        by_cases hb : Acc univ b
        · exact below b hb (by simpa only [R,if_pos hb] using h)
        · have hh : a < b ∧ ∀ y < b, y ≤ a := by simpa only [R,if_neg hb,mem_setOf_eq] using h
          exact hh.1
      cofinal := fun {a b} h => by
        by_cases hb : Acc univ b
        · obtain ⟨t,ht,hat⟩ := cofinal b hb a h; exact ⟨t,by simpa only [R,if_pos hb] using ht,hat.le⟩
        · obtain ⟨t,ht,mx⟩ : ∃ t < b, ∀ y < b, y ≤ t := by
            by_contra! fail
            exact hb ⟨⟨a,h⟩,fun t ht => by obtain ⟨z,hz,htz⟩ := fail t ht; exact ⟨z,trivial,htz,hz⟩⟩
          exact ⟨t,by simpa only [R,if_neg hb,mem_setOf_eq] using And.intro ht mx,mx a h⟩
      closed := fun {a b} hab h => by
        have hb := lim h
        rw [show R b = S b from if_pos hb] at h ⊢
        exact closed b hb a hab h
      coherent := fun {a b} hab h => by
        have hb := lim h
        have ha := acc_mono (subset_univ _) h
        rw [show R b = S b from if_pos hb] at h ⊢
        rw [show R a = S a from if_pos ha]
        exact coherent b hb a hab h }
    refine ⟨C,?_⟩
    rintro ⟨T,hT,thr⟩
    apply none ⟨T,hT,?_⟩
    intro a ha
    have eq : R a = S a := if_pos (acc_mono (subset_univ _) ha)
    exact eq ▸ thr a ha

end Square
