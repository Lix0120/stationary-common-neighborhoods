import StationaryPH.Threading.Paired

namespace Threading

open Set
universe u v
variable {K : Type u} [LinearOrder K] {A : Type v} [AddCommGroup A] {Φ : Total K A}

def Compatible {P : Type*} [Preorder P] (p q : P) : Prop := ∃ r, r ≤ p ∧ r ≤ q

def Separative (P : Type*) [Preorder P] : Prop := ∀ p q : P, ¬p ≤ q → ∃ r ≤ p, ¬Compatible r q

theorem Thread.le_of_compatible {p q : Thread Φ} (hc : Compatible p q) (h : q.height ≤ p.height) : p ≤ q := by
  obtain ⟨r,hrp,hrq⟩ := hc
  exact ⟨h,fun a => (hrp.rows ⟨a.val,a.prop.trans h⟩).symm.trans (hrq.rows a)⟩

theorem Paired.le_of_compatible {p q : Paired K A} (hc : Compatible p q) (h : q.condition.height ≤ p.condition.height) : p ≤ q := by
  obtain ⟨r,hrp,hrq⟩ := hc
  refine ⟨⟨h,fun a b hab => ?_⟩,fun a => (hrp.rows ⟨a.val,a.prop.trans h⟩).symm.trans (hrq.rows a)⟩
  exact (hrp.condition.rows ⟨a.val,a.prop.trans h⟩ ⟨b.val,b.prop.trans h⟩ hab).symm.trans (hrq.condition.rows a b hab)

private def changeRow {γ : K} (ψ : One (Iic γ) A) (a : K) (e : A) : One (Iic γ) A :=
  fun x ξ => if x.val = γ ∧ ξ.val = a then ψ x ξ + e else ψ x ξ

private theorem changeRow_class {γ : K} (ψ : One (Iic γ) A) (a : K) (e : A) (x : Iic γ) :
    rowClass (changeRow ψ a e x) = rowClass (ψ x) := by
  apply (rowClass_eq_iff _ _).mpr
  apply ((Set.finite_singleton a).preimage (Subtype.val_injective (p := (· ∈ Iio x.val))).injOn).subset
  intro ξ he
  by_contra hout
  apply he
  change ¬ξ.val = a at hout
  simp [changeRow,hout]

private theorem changeRow_old {γ : K} (ψ : One (Iic γ) A) (a : K) (e : A) (x : Iic γ) (hx : x.val < γ) :
    changeRow ψ a e x = ψ x := by funext ξ; simp [changeRow,hx.ne]

private theorem changeRow_ne {γ a : K} (ψ : One (Iic γ) A) (ha : a < γ) {e : A} (he : e ≠ 0) :
    changeRow ψ a e ⟨γ,le_rfl⟩ ≠ ψ ⟨γ,le_rfl⟩ := by
  intro h
  have hv := congrFun h ⟨a,ha⟩
  exact he (by simpa [changeRow] using hv)

/-- The threading forcing is separative for nontrivial coefficients. -/
theorem Thread.separative [Nontrivial A] : Separative (Thread Φ) := by
  intro p q hp
  by_cases hc : Compatible p q
  · have hlt := lt_of_not_ge (fun h => hp (Thread.le_of_compatible hc h))
    have hqp := Thread.le_of_compatible (p := q) (q := p) (by obtain ⟨r,h₁,h₂⟩ := hc; exact ⟨r,h₂,h₁⟩) hlt.le
    obtain ⟨e,he⟩ := exists_ne (0 : A)
    let t : Thread Φ := ⟨q.height,changeRow q.rows p.height e,q.thread.congr_rows (changeRow_class _ _ _)⟩
    refine ⟨t,⟨hlt.le,fun a => ?_⟩,fun h => ?_⟩
    · exact (changeRow_old _ _ _ ⟨a.val,a.prop.trans hlt.le⟩ (a.prop.trans_lt hlt)).trans (hqp.rows a)
    · exact changeRow_ne q.rows hlt he ((Thread.le_of_compatible h (le_refl q.height)).rows ⟨q.height,le_rfl⟩)
  · exact ⟨p,le_rfl,hc⟩

/-- The equal-height suborder is separative for nontrivial coefficients. -/
theorem Paired.separative [Nontrivial A] : Separative (Paired K A) := by
  intro p q hp
  by_cases hc : Compatible p q
  · have hlt := lt_of_not_ge (fun h => hp (Paired.le_of_compatible hc h))
    have hqp := Paired.le_of_compatible (p := q) (q := p) (by obtain ⟨r,h₁,h₂⟩ := hc; exact ⟨r,h₂,h₁⟩) hlt.le
    obtain ⟨e,he⟩ := exists_ne (0 : A)
    let t : Paired K A := ⟨q.condition,changeRow q.rows p.condition.height e,q.thread.congr_rows (changeRow_class _ _ _)⟩
    refine ⟨t,⟨hqp.condition,fun a => ?_⟩,fun h => ?_⟩
    · exact (changeRow_old _ _ _ ⟨a.val,a.prop.trans hlt.le⟩ (a.prop.trans_lt hlt)).trans (hqp.rows a)
    · exact changeRow_ne q.rows hlt he ((Paired.le_of_compatible h (le_refl q.condition.height)).rows ⟨q.condition.height,le_rfl⟩)
  · exact ⟨p,le_rfl,hc⟩

end Threading
