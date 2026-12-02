import StationaryPH.Shioya.Projection
import StationaryPH.Forcing.Boolean

namespace Shioya.Projection
open Set Cardinal Forcing
universe u
variable {κ : Cardinal.{u}} {P Q R : Type u} [PartialOrder P] [PartialOrder Q] [PartialOrder R]
variable (π : Projection κ P Q)

/-- The Boolean value of a name from the target forcing. -/
noncomputable def pull (b : RegularOpen Q) : RegularOpen P :=
  RegularOpen.ofDense (fun p => ∀ d : π.dom, d.val ≤ p → π.map d ∈ b.val)
    (fun h hp d hd => hp d (hd.trans h)) (by
      intro p hd d dp
      rw [← show (Heyting.Regular.toRegular b.val).val = b.val from b.prop.eq]
      apply (mem_regularize _ _).2
      intro q hq
      obtain ⟨x,xd,xq⟩ := π.toProjection.lift d q hq
      obtain ⟨y,yx,hy⟩ := hd x.val ((show x.val ≤ d.val from xd).trans dp)
      obtain ⟨z,mz,zy⟩ := π.dense y
      exact ⟨π.map ⟨z,mz⟩,(π.toProjection.mono (show (⟨z,mz⟩ : π.dom) ≤ x from zy.trans yx)).trans xq,
        hy ⟨z,mz⟩ zy⟩)

theorem mem_pull (p : P) (b : RegularOpen Q) :
    p ∈ (π.pull b).val ↔ ∀ d : π.dom, d.val ≤ p → π.map d ∈ b.val := Iff.rfl

theorem mem_pull_dom (d : π.dom) (b : RegularOpen Q) :
    d.val ∈ (π.pull b).val ↔ π.map d ∈ b.val :=
  ⟨fun h => (π.mem_pull _ _).1 h d le_rfl,fun h _ ed => b.val.lower (π.toProjection.mono ed) h⟩

private theorem mem_of_dense {b : RegularOpen P} {p : P}
    (h : ∀ d : π.dom, d.val ≤ p → d.val ∈ b.val) : p ∈ b.val := by
  rw [← show (Heyting.Regular.toRegular b.val).val = b.val from b.prop.eq]
  apply (mem_regularize _ _).2
  intro q qp
  obtain ⟨d,md,dq⟩ := π.dense q
  exact ⟨d,dq,h ⟨d,md⟩ (dq.trans qp)⟩

/-- Equality of Boolean values below a condition on a dense domain. -/
theorem inf_eq_iff (sep : Separative P) (p : P) (a b : RegularOpen P) :
    iota p ⊓ a = iota p ⊓ b ↔ ∀ d : π.dom, d.val ≤ p → (d.val ∈ a.val ↔ d.val ∈ b.val) := by
  have mem (q : P) : q ∈ (iota p).val ↔ q ≤ p := (iota_le_iff q _).symm.trans (iota_le_iota_iff sep q p)
  constructor
  · intro eq d dp
    have eq' := congrArg (fun t : RegularOpen P => d.val ∈ t.val) eq
    change (_ ∧ _) = (_ ∧ _) at eq'
    exact ⟨fun h => ((eq_iff_iff.mp eq').1 ⟨(mem _).2 dp,h⟩).2,
      fun h => ((eq_iff_iff.mp eq').2 ⟨(mem _).2 dp,h⟩).2⟩
  · intro h
    apply Subtype.ext
    apply SetLike.ext
    intro q
    change (_ ∧ _) ↔ (_ ∧ _)
    constructor
    · rintro ⟨qp,ha⟩
      exact ⟨qp,π.mem_of_dense fun d dq => (h d (dq.trans ((mem _).1 qp))).1 (a.val.lower dq ha)⟩
    · rintro ⟨qp,hb⟩
      exact ⟨qp,π.mem_of_dense fun d dq => (h d (dq.trans ((mem _).1 qp))).2 (b.val.lower dq hb)⟩

theorem pull_comp (ψ : Projection κ Q R) (hu : ℵ₀ < κ) (complete : CompletelyClosed κ P)
    (b : RegularOpen R) : (π.comp ψ hu complete).pull b = π.pull (ψ.pull b) := by
  let σ := π.comp ψ hu complete
  have dom (d : σ.dom) : d.val ∈ π.preimage ψ.dom := d.prop
  have agree (d : σ.dom) : d.val ∈ (σ.pull b).val ↔ d.val ∈ (π.pull (ψ.pull b)).val := by
    let x : π.dom := ⟨d.val,(dom d).choose⟩
    let y : ψ.dom := ⟨π.map x,(dom d).choose_spec⟩
    exact (σ.mem_pull_dom d b).trans ((ψ.mem_pull_dom y b).symm.trans (π.mem_pull_dom x _).symm)
  apply Subtype.ext
  exact SetLike.ext fun p => ⟨fun h => σ.mem_of_dense fun d dp => (agree d).1 ((σ.pull b).val.lower dp h),
    fun h => σ.mem_of_dense fun d dp => (agree d).2 ((π.pull (ψ.pull b)).val.lower dp h)⟩

end Shioya.Projection
