import StationaryPH.Iteration.OrdinalPower
import StationaryPH.Forcing.ForcedQuotient

namespace Forcing.ForcingProjection
open Set FirstOrder SetFormula Extraction.InternalSets Threading
universe u
noncomputable section
variable {P Q I : Type u} [Preorder P] [OrderTop P] [Preorder Q]

private def univGround : Checked.Ground (Set.univ : Set (Name P)) (Set.univ : Set ZFSet.{u}) :=
  ⟨fun _ _ => trivial,fun _ _ => trivial⟩

def fullQuotientNames (π : ForcingProjection Q P) (v : Q ↪ ZFSet.{u}) (i : I → ZFSet.{u}) :
    QuotientNames π (univGround (P := P)) I where
  idx j := ⟨i j,trivial⟩
  obj x := ⟨v x,trivial⟩
  idxSet := ⟨check (ZFSet.range i),trivial⟩
  objSet := ⟨check (ZFSet.range v),trivial⟩
  idx_eq := rfl
  obj_eq := rfl
  order := ⟨orderCode v,trivial⟩
  edge := fun x y => pair_mem_orderCode v.injective x y
  quotient := ⟨π.quotientTags.toName v,trivial⟩
  quotient_eq := rfl
  obj_inj := v.injective

end
end Forcing.ForcingProjection

namespace Threading
open Set Cardinal Forcing Forcing.SetFormula
universe u
noncomputable section

/-- R forces dense intersections for arbitrary names on the dense equal-height suborder
of the threading power in (8.1). -/
theorem forces_thread_power_intersection {κ : Cardinal.{u}} (hr : κ.IsRegular) {η : Ordinal.{u}}
    (pos : η ≠ 0) (hη : η < κ.ord) {A I : Type u} [AddCommGroup A] (hI : #I < κ)
    (v : ThreadsAtHeight κ.ord.toType A (OtherCoordinates pos) ↪ ZFSet.{u}) (i : I → ZFSet.{u}) :
    letI := Cardinal.toTypeOrderBot (aleph0_pos.trans_le hr.1).ne'
    let C := (powerProjection κ A (OtherCoordinates pos)).fullQuotientNames v i
    ∀ (a : Name (Approx κ.ord.toType A)) (p : Approx κ.ord.toType A),
      Holds (Set.univ : Set (Name (Approx κ.ord.toType A)))
        ((ForcingProjection.QuotientNames.lowerF ⊓ ForcingProjection.QuotientNames.denseF).imp
          ForcingProjection.QuotientNames.intersectionF) (C.env ⟨a,trivial⟩) p := by
  letI := Cardinal.toTypeOrderBot (aleph0_pos.trans_le hr.1).ne'
  intro C a p
  exact C.forces_intersection (threadsAtHeight_distributive hr (otherCoordinates_small pos hη)) hI ⟨a,trivial⟩ p

end
end Threading
