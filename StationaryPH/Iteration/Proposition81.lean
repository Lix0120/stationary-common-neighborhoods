import StationaryPH.Iteration.PowerExtension
import StationaryPH.Iteration.ForcesPower

namespace Threading.Material
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets Levy
universe u
noncomputable section
variable {κ : Cardinal.{u}} {M : Set ZFSet.{u}} {A : Type u} [AddCommGroup A]
private abbrev K (κ : Cardinal.{u}) := κ.ord.toType

/-- Every condition forces regularity of the checked ordinal κ. -/
def PreservesRegular (κ : Cardinal.{u}) (S : Type u) [Preorder S] [OrderTop S] :=
  ∀ s : S, Holds (Set.univ : Set (Name S)) regularOrdinalF (fun _ => ⟨check (ordinalSet κ),trivial⟩) s

theorem preservesRegular_of_distributive {S : Type u} [Preorder S] [OrderTop S] (hr : κ.IsRegular)
    (h : Descent.Distributive κ S) : PreservesRegular κ S := fun s =>
  forces_regularOrdinal_of_distributive (T := (Set.univ : Set (Name S))) hr h (fun y => ⟨check (ordinalValue y),trivial⟩) (fun _ => rfl) _ rfl s

/-- Proposition 8.1. The dense-suborder isomorphism is `Threading.ordinal_iteration_equivalence`.
In the approximation extension, for 0 < η < κ the full-support power T^η is
<κ-distributive and preserves the regularity of κ. The generic family is
nontrivial in the approximation extension. A generic thread trivializes the family. -/
theorem proposition_8_1 [Nontrivial A] (hr : κ.IsRegular) (h₂ : ℵ_ 2 ≤ κ) (W : ZFCMinus M) (pw : HasPowerSet M)
    (hk : ordinalSet κ ∈ M) (C : GroupIn M A) :
    letI := Cardinal.toTypeOrderBot (aleph0_pos.trans_le hr.1).ne'
    let w := Approx.code (entryCoding (K := K κ) C.code)
    let u := fun s : InternalApprox (κ := κ) M C.code => w s.1
    ∀ r : Set (InternalApprox (κ := κ) M C.code), GenericOver M u r → extension M u r = Set.univ →
      let G := Subtype.val '' r
      let U := extension M w G
      ∃ (gen : GenericOver M w G) (high : ∀ a, ∃ p ∈ G, a ≤ p.height),
        let Φ := genericTwo G high
        let e := positionCode (ordinalPosition (K := K κ)) C.code
        TwoCoherent Φ ∧ subsetCode e.two (twoGraph Φ) ∈ U ∧
          (∀ ψ, subsetCode e.one (oneGraph ψ) ∈ U → ¬Trivializes Φ ψ) ∧
          (∀ (η : Ordinal.{u}) (_pos : η ≠ 0), η < κ.ord →
            Descent.Distributive κ (η.toType → Thread Φ) ∧ PreservesRegular κ (η.toType → Thread Φ)) ∧
          (∀ T : Set (Thread Φ), GenericOver U (threadCode C.code high gen.dir gen.up) T →
            ∃ ψ, Trivializes Φ ψ ∧ subsetCode e.one (oneGraph ψ) ∈ extension U (threadCode C.code high gen.dir gen.up) T) := by
  letI := Cardinal.toTypeOrderBot (aleph0_pos.trans_le hr.1).ne'
  intro w u r gen ambient G U
  have hu : ℵ₁ < κ := (aleph_lt_aleph.2 (show (1 : Ordinal.{u}) < 2 by norm_num)).trans_le h₂
  obtain ⟨_,rc,gr,equal⟩ := intrinsic_generic_transfer W pw hr (aleph0_lt_aleph_one.trans hu) hk C.code C.carrier C.sub r gen ambient
  let high := generic_heights W.transitive gr (heightSets_mem C.code W hk rc)
  obtain ⟨coh,mem,non,thread⟩ := generic_nontrivial_then_trivial hr hu W pw hk C rc gr
  refine ⟨gr,high,coh,mem,non,?_,thread⟩
  intro η pos hη
  have h := thread_power_distributive hr W pw hk C rc gr ((equal M).symm.trans ambient) pos hη
  exact ⟨h,preservesRegular_of_distributive hr h⟩

end
end Threading.Material
