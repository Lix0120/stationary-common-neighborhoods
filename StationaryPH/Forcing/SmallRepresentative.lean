import StationaryPH.Forcing.Mixing

namespace Forcing
open Set Cardinal
universe u
variable {P K : Type u} [Preorder P]

/-- For each label and condition choose one active subname. Recursion on the original name
gives at most κ tags at each node. -/
theorem small_name_of_indexed_hull {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hK : #K ≤ κ)
    (w : P → ZFSet.{u}) (hw : Function.Injective w) (hP : HasHereditarySizeLE κ (ZFSet.range w))
    (p₀ : P) (R : K → Name P → P → Prop)
    (unique : ∀ k x y r, r ≤ p₀ → R k x r → R k y r → Name.ForcesEq x y r)
    (step : ∀ k x p, p ≤ p₀ → R k x p → ∀ i : x.index, ∀ q ≤ p, q ≤ x.condition i →
      ∃ r ≤ q, ∃ l, R l (x.child i) r)
    (x : Name P) (k : K) (p : P) (hp : p ≤ p₀) (hx : R k x p) :
    ∃ y : Name P, HasHereditarySizeLE κ (y.code w) ∧ Name.ForcesEq x y p := by
  classical
  let inc (q : P) : (ZFSet.range w).toSet := ⟨w q,ZFSet.mem_range.2 ⟨q,rfl⟩⟩
  have hinj : Function.Injective inc := fun _ _ h => hw (congrArg Subtype.val h)
  have hcard := (mk_le_of_injective ((equivShrink _).injective.comp hinj)).trans hP.card
  induction x generalizing k p with
  | mk I a s ih =>
    let S := {z : K × P // z.2 ≤ p ∧ ∃ i : I, z.2 ≤ s i ∧ R z.1 (a i) z.2}
    let j (z : S) := z.2.2.choose
    have active (z : S) : z.1.2 ≤ s (j z) ∧ R z.1.1 (a (j z)) z.1.2 := z.2.2.choose_spec
    choose b hsmall he using fun z : S => ih (j z) z.1.1 z.1.2 (z.2.1.trans hp) (active z).2
    let y := Name.mk S b (fun z => z.1.2)
    have hS : #S ≤ κ := (mk_subtype_le _).trans (by simp only [mk_prod,lift_id]; exact (mul_le_mul' hK hcard).trans_eq (mul_eq_self hκ))
    refine ⟨y,hereditarySize_of_subset_range hκ hS
      (fun z => HasHereditarySizeLE.pair hκ (hsmall z) (hP.mem (ZFSet.mem_range.2 ⟨z.1.2,rfl⟩))) (fun _ h => h),?_⟩
    constructor
    · intro i q hq hqs
      obtain ⟨r,hr,l,hl⟩ := step k (.mk I a s) p hp hx i q hq hqs
      let z : S := ⟨(l,r),hr.trans hq,⟨i,hr.trans hqs,hl⟩⟩
      exact ⟨r,hr,z,le_rfl,Name.forcesEq_trans (unique l (a i) (a (j z)) r ((hr.trans hq).trans hp) hl (active z).2) (he z)⟩
    · intro z q _ hq
      exact ⟨q,le_rfl,j z,hq.trans (active z).1,Name.forcesEq_mono hq (he z)⟩

end Forcing
