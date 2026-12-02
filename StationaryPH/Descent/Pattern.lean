import StationaryPH.Descent.Tree

namespace Descent

open Set Cardinal Extraction
universe u
variable {κ Λ : Cardinal.{u}} {P : Type u} [Preorder P]

/-- Possible membership below `p`, as in Lemma 2.4. -/
def possible {L V : Type*} (M : P → L → V → Prop) (i : L) (p : P) : Set V :=
  {x | ∃ q ≤ p, M q i x}

theorem possible_mono {L V : Type*} (M : P → L → V → Prop) (i : L) : Monotone (possible M i) := by
  intro p q hp x hx
  obtain ⟨r,hr,hm⟩ := hx
  exact ⟨r,hr.trans hp,hm⟩

/-- The ground-model common-neighborhood argument of Lemma 2.5 from the cover and (2.2). -/
theorem stationaryPattern_of_cover (hκ : κ.IsRegular) (hinf : ℵ₀ ≤ Λ) (hΛ : Λ < κ)
    (hp : ∀ θ, ℵ₀ ≤ θ → θ < κ → θ ^< Λ < κ) (p₀ : P)
    (hc : ClosedBelow (Order.succ Λ) (univ : Set P))
    (c : PairColoring κ.ord.toType Λ.ord.toType)
    (M : P → Λ.ord.toType → κ.ord.toType → Prop)
    (hM : ∀ {p q : P}, q ≤ p → ∀ {i x}, M p i x → M q i x)
    {A : Set κ.ord.toType} (hA : Stationary A)
    (hcover : ∀ x ∈ A, ∀ p ≤ p₀, ∃ q ≤ p, ∃ i, M q i x)
    (hedge : ∀ p ≤ p₀, ∀ i x y, x ≠ y → M p i x → M p i y →
      ∀ C, IsClub C → ∃ q ≤ p, ∃ z ∈ C, M q i z ∧ z ∈ neighbors c i x ∧ z ∈ neighbors c i y) :
    ∃ (B : Set κ.ord.toType) (i : Λ.ord.toType), StationaryPattern c i B := by
  classical
  have cover (p : P) (hpp : p ≤ p₀) (x) (hx : x ∈ A) : ∃ i, x ∈ possible M i p := by
    obtain ⟨q,hq,i,hi⟩ := hcover x hx p hpp
    exact ⟨i,q,hq,hi⟩
  obtain ⟨p,hp₀,i,hi⟩ := descend_cover_below hκ hinf hΛ hp p₀ hc (possible M) (possible_mono M) hA cover
  let B := possible M i p
  refine ⟨B,i,?_⟩
  intro F hFB hF
  have hq (x : F) : ∃ q ≤ p, M q i x.val := hFB x.prop
  choose q hqp hqx using hq
  let D := insert p (range q)
  have hs : #D < κ := mk_insert_le.trans_lt (add_lt_of_lt (hinf.trans hΛ.le)
    (mk_range_le.trans_lt hF) (one_lt_aleph0.trans (hinf.trans_lt hΛ)))
  have hDp : D ⊆ Iic p := by
    rintro z (he | ⟨x,rfl⟩)
    · exact he.le
    · exact hqp x
  have hZ := hi D hDp hs
  obtain ⟨b,hb⟩ := exists_strict_bound hκ hF
  letI := Cardinal.noMaxOrder (hinf.trans hΛ.le)
  intro C hC
  obtain ⟨z,hz,hzC,hzb⟩ := hZ (C ∩ Ioi b) (hC.inter (IsClub.Ioi b) hκ (hinf.trans_lt hΛ))
  refine ⟨z,⟨hz p (mem_insert _ _),?_⟩,hzC⟩
  intro x hx C' hC'
  let x' : F := ⟨x,hx⟩
  have hne : x ≠ z := ((hb x hx).trans hzb).ne
  obtain ⟨r,hr,hrz⟩ := hz (q x') (mem_insert_of_mem _ (mem_range_self _))
  obtain ⟨q',hq',u,hu,hum,hux,huz⟩ := hedge r ((hr.trans (hqp x')).trans hp₀) i x z hne
    (hM hr (hqx x')) hrz C' hC'
  refine ⟨u,⟨⟨q',(hq'.trans hr).trans (hqp x'),hum⟩,?_⟩,hu⟩
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact hux
  · exact (Finset.mem_singleton.mp hy).symm ▸ huz

end Descent
