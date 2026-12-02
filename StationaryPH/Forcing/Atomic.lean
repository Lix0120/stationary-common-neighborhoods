import StationaryPH.Forcing.Names

/-! Atomic forcing for recursive names. The order q ≤ p means q extends p. -/

namespace Forcing.Name

universe u
variable {P : Type u} [Preorder P]

/-- Equality by mutual containment on a dense set below each active tag. -/
def ForcesEq : Name P → Name P → P → Prop
  | .mk _ x a, .mk _ y b, p =>
    (∀ i q, q ≤ p → q ≤ a i → ∃ r ≤ q, ∃ j, r ≤ b j ∧ ForcesEq (x i) (y j) r) ∧
    (∀ j q, q ≤ p → q ≤ b j → ∃ r ≤ q, ∃ i, r ≤ a i ∧ ForcesEq (x i) (y j) r)

def ForcesMem (x : Name P) : Name P → P → Prop
  | .mk _ y b, p => ∀ q ≤ p, ∃ r ≤ q, ∃ j, r ≤ b j ∧ ForcesEq x (y j) r

theorem forcesEq_mono {x y : Name P} {p q : P} (hq : q ≤ p)
    (h : ForcesEq x y p) : ForcesEq x y q := by
  cases x with | mk _ x a =>
    cases y with | mk _ y b =>
      exact ⟨fun i r hr => h.1 i r (hr.trans hq), fun j r hr => h.2 j r (hr.trans hq)⟩

theorem forcesMem_mono {x y : Name P} {p q : P} (hq : q ≤ p)
    (h : ForcesMem x y p) : ForcesMem x y q := by
  cases y
  exact fun r hr => h r (hr.trans hq)

theorem forcesEq_refl (x : Name P) (p : P) : ForcesEq x x p := by
  induction x generalizing p with
  | mk _ x a ih =>
    exact ⟨fun i q _ h => ⟨q,le_rfl,i,h,ih i q⟩, fun i q _ h => ⟨q,le_rfl,i,h,ih i q⟩⟩

theorem forcesEq_symm {x y : Name P} {p : P} (h : ForcesEq x y p) : ForcesEq y x p := by
  induction x generalizing y p with
  | mk _ x a ih =>
    cases y with | mk _ y b =>
      constructor
      · intro j q hq hb
        obtain ⟨r,hr,i,ha,he⟩ := h.2 j q hq hb
        exact ⟨r,hr,i,ha,ih i he⟩
      · intro i q hq ha
        obtain ⟨r,hr,j,hb,he⟩ := h.1 i q hq ha
        exact ⟨r,hr,j,hb,ih i he⟩

theorem forcesEq_trans {x y z : Name P} {p : P} (h : ForcesEq x y p) (g : ForcesEq y z p) :
    ForcesEq x z p := by
  induction x generalizing y z p with
  | mk _ x a ih =>
    cases y with | mk _ y b =>
      cases z with | mk _ z c =>
        constructor
        · intro i q hq ha
          obtain ⟨r,hr,j,hb,he⟩ := h.1 i q hq ha
          obtain ⟨s,hs,k,hc,hf⟩ := g.1 j r (hr.trans hq) hb
          exact ⟨s,hs.trans hr,k,hc,ih i (forcesEq_mono hs he) hf⟩
        · intro k q hq hc
          obtain ⟨r,hr,j,hb,hf⟩ := g.2 k q hq hc
          obtain ⟨s,hs,i,ha,he⟩ := h.2 j r (hr.trans hq) hb
          exact ⟨s,hs.trans hr,i,ha,ih i he (forcesEq_mono hs hf)⟩

theorem forcesMem_of_dense {x y : Name P} {p : P}
    (h : ∀ q ≤ p, ∃ r ≤ q, ForcesMem x y r) : ForcesMem x y p := by
  cases y with | mk _ y b =>
    intro q hq
    obtain ⟨r,hr,he⟩ := h q hq
    obtain ⟨s,hs,j,hb,hj⟩ := he r le_rfl
    exact ⟨s,hs.trans hr,j,hb,hj⟩

theorem forcesMem_congr {x y t z : Name P} {p : P} (hxy : ForcesEq x y p)
    (htz : ForcesEq t z p) (h : ForcesMem x t p) : ForcesMem y z p := by
  cases t with | mk _ t b =>
    cases z with | mk _ z c =>
      intro q hq
      obtain ⟨r,hr,j,hb,hj⟩ := h q hq
      obtain ⟨s,hs,k,hc,hk⟩ := htz.1 j r (hr.trans hq) hb
      exact ⟨s,hs.trans hr,k,hc,forcesEq_trans
        (forcesEq_mono ((hs.trans hr).trans hq) (forcesEq_symm hxy))
        (forcesEq_trans (forcesEq_mono hs hj) hk)⟩

section Ground
variable [OrderTop P]
theorem forcesEq_check_iff (x y : ZFSet.{u}) (p : P) :
    ForcesEq (check x) (check y) p ↔ x = y := by
  constructor
  · induction x using ZFSet.inductionOn generalizing y p with
    | h x ih =>
      intro h
      rw [check_eq x, check_eq y] at h
      apply ZFSet.ext
      intro z
      constructor
      · intro hz
        let i := equivShrink x.toSet ⟨z,hz⟩
        obtain ⟨r,_,j,_,he⟩ := h.1 i p le_rfl le_top
        have he' := ih _ ((equivShrink x.toSet).symm i).property _ r he
        have hz' : z = ((equivShrink y.toSet).symm j).val := by simpa [i] using he'
        exact hz' ▸ ((equivShrink y.toSet).symm j).property
      · intro hz
        let j := equivShrink y.toSet ⟨z,hz⟩
        obtain ⟨r,_,i,_,he⟩ := h.2 j p le_rfl le_top
        have he' := ih _ ((equivShrink x.toSet).symm i).property _ r he
        have hz' : ((equivShrink x.toSet).symm i).val = z := by simpa [j] using he'
        exact hz' ▸ ((equivShrink x.toSet).symm i).property
  · rintro rfl
    exact forcesEq_refl _ _

theorem forcesMem_check_iff (x y : ZFSet.{u}) (p : P) :
    ForcesMem (check x) (check y) p ↔ x ∈ y := by
  rw [check_eq y]
  constructor
  · intro h
    obtain ⟨r,_,i,_,he⟩ := h p le_rfl
    rw [(forcesEq_check_iff _ _ _).mp he]
    exact ((equivShrink y.toSet).symm i).property
  · intro h q hq
    let i := equivShrink y.toSet ⟨x,h⟩
    refine ⟨q,le_rfl,i,le_top,(forcesEq_check_iff _ _ _).mpr ?_⟩
    simp [i]

end Ground
end Forcing.Name
