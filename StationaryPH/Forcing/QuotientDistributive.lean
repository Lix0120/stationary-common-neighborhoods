import StationaryPH.Descent.Distributive
import StationaryPH.Forcing.NameProjection

namespace Forcing.ForcingProjection
open Set Cardinal
universe u
variable {P Q I : Type u} [Preorder P] [Preorder Q] {κ : Cardinal.{u}}

/-- The dense-open intersection in the quotient of a distributive forcing. The predicate
`D i x s` says that `s` forces `x ∈ D i`. -/
theorem quotient_dense_intersection (π : ForcingProjection Q P) (dis : Descent.Distributive κ Q)
    (small : #I < κ) {p₀ : P} (D : I → Q → P → Prop)
    (mono : ∀ i x s r, r ≤ s → D i x s → D i x r)
    (lower : ∀ i x y, x ≤ y → ∀ s ≤ p₀, s ≤ π.map x → D i y s → D i x s)
    (dense : ∀ i x, ∀ s ≤ p₀, s ≤ π.map x → ∃ r ≤ s, ∃ y ≤ x, r ≤ π.map y ∧ D i y r)
    (x : Q) (s : P) (hs : s ≤ p₀) (hx : s ≤ π.map x) :
    ∃ r ≤ s, ∃ y ≤ x, r ≤ π.map y ∧ ∀ i, D i y r := by
  obtain ⟨b,hb,eb⟩ := π.lift x s hx
  let F (i : I) := {t : Q | (t ≤ b ∧ D i t (π.map t)) ∨ ∀ u ≤ t, ¬u ≤ b}
  have fl (i : I) : IsLowerSet (F i) := by
    rintro z t h (⟨hz,hd⟩|hz)
    · have tb := h.trans hz
      exact .inl ⟨tb,lower i t z h (π.map t) ((π.mono tb).trans (eb.trans hs)) le_rfl (mono i z _ _ (π.mono h) hd)⟩
    · exact .inr fun u hu => hz u (hu.trans h)
  have fd (i : I) (t : Q) : ∃ z ≤ t, z ∈ F i := by
    by_cases ok : ∃ u ≤ t, u ≤ b
    · obtain ⟨u,ut,ub⟩ := ok
      obtain ⟨r,_,y,yu,ry,dy⟩ := dense i u (π.map u) ((π.mono ub).trans (eb.trans hs)) le_rfl
      obtain ⟨z,zy,zr⟩ := π.lift y r ry
      have zb := zy.trans (yu.trans ub)
      exact ⟨z,zy.trans (yu.trans ut),.inl ⟨zb,lower i z y zy (π.map z) ((π.mono zb).trans (eb.trans hs)) le_rfl (mono i y r _ zr dy)⟩⟩
    · exact ⟨t,le_rfl,.inr (fun u hu e => ok ⟨u,hu,e⟩)⟩
  obtain ⟨y,yb,all⟩ := dis I small F fl fd b
  exact ⟨π.map y,(π.mono yb).trans eb,y,yb.trans hb,le_rfl,
    fun i => ((all i).resolve_right (fun e => e y le_rfl yb)).2⟩

end Forcing.ForcingProjection
