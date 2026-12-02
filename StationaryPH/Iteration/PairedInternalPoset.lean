import StationaryPH.Iteration.PairedInternalClosure
import StationaryPH.Iteration.ThreadGeneric

namespace Threading.Material
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {κ : Cardinal.{u}} {A : Type u} [AddCommGroup A]

/-- The carrier of the equal-height suborder in M, from the approximation forcing in M. -/
theorem InternalPaired.range_mem (c : A ↪ ZFSet.{u}) (W : ZFCMinus M) (hk : ℵ₀ ≤ κ)
    (kM : Levy.ordinalSet κ ∈ M) (coeff : ZFSet.range c ∈ M) (rM : internalCarrier M κ c ∈ M) :
    ZFSet.range (fun p : InternalPaired (κ := κ) M c => pairedCode c p.1) ∈ M := by
  let g : InternalApprox (κ := κ) M c → Approx κ.ord.toType A := Subtype.val
  let e : OldPairs g ↪ OldPair κ.ord.toType A := ⟨oldPairOf g,by
    intro x y he
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (congrArg (fun z : OldPair κ.ord.toType A => z.1.1) he))
      (Subtype.ext (congrArg (fun z : OldPair κ.ord.toType A => z.1.2) he))⟩
  have src := oldPairs_mem c g W ((InternalApprox.range_code c).symm ▸ rM) kM
  have image := boundedPairs_mem c e W kM coeff src
  have zM : c 0 ∈ M := W.transitive coeff (ZFSet.mem_range.2 ⟨0,rfl⟩)
  convert image using 1
  apply ZFSet.ext; intro z; rw [ZFSet.mem_range,ZFSet.mem_range]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨a,hm,hn,h⟩ := internalPaired_representation c W hk kM zM p
    let j : OldPairs g := ⟨(⟨a.1.1,hm⟩,⟨a.1.2,hn⟩),a.2⟩
    exact ⟨j,(congrArg (pairedCode c) h).trans hp⟩
  · rintro ⟨j,hj⟩
    exact ⟨⟨boundedPair (e j),W.transitive image (ZFSet.mem_range.2 ⟨j,rfl⟩)⟩,hj⟩

theorem InternalPaired.posetIn (c : A ↪ ZFSet.{u}) (W : ZFCMinus M) (hk : ℵ₀ ≤ κ)
    (kM : Levy.ordinalSet κ ∈ M) (coeff : ZFSet.range c ∈ M) (rM : internalCarrier M κ c ∈ M) :
    PosetIn M (fun p : InternalPaired (κ := κ) M c => pairedCode c p.1) := by
  have ran := InternalPaired.range_mem c W hk kM coeff rM
  exact ⟨fun p => p.2,ran,paired_order_mem_of c Subtype.val W ran⟩

def InternalPaired.orderTop [OrderBot κ.ord.toType] (c : A ↪ ZFSet.{u}) (W : ZFCMinus M) :
    OrderTop (InternalPaired (κ := κ) M c) where
  top := ⟨⊤,by
    change ZFSet.pair ((⊤ : Approx κ.ord.toType A).code (entryCoding c)) (threadRows c (⊤ : Paired κ.ord.toType A).rows) ∈ M
    rw [Approx.code_top]
    have hr : threadRows c (⊤ : Paired κ.ord.toType A).rows = ∅ := by
      apply (ZFSet.eq_empty _).2
      intro x hx; obtain ⟨⟨a,z⟩,_⟩ := ZFSet.mem_range.1 hx
      exact (not_lt_of_ge (show a.1 ≤ z.1 from a.2.trans bot_le)) z.2
    rw [hr]
    exact W.pairCode_mem W.empty_mem W.empty_mem⟩
  le_top p := show p.1 ≤ ⊤ from le_top

end
end Threading.Material
