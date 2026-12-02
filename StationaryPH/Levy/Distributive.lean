import StationaryPH.Levy.Ground
import StationaryPH.Levy.Closure
import StationaryPH.Forcing.ShortRestrictions

namespace Levy
open Set Cardinal Forcing Extraction
universe u
noncomputable section
variable {ν κ : Cardinal.{u}} (hν : ν.IsRegular)
local notation "D" => groundPoset ν κ (Cardinal.IsRegular.aleph0_le hν)

/-- The ground collapse is <ν-closed. The union is a lower bound. -/
theorem groundClosed : ClosedBelow ν (univ : Set (D).Condition) := by
  intro δ _ hd f ha _
  let x := ZFSet.sUnion (ZFSet.range ((D).code ∘ f))
  have vx : Valid ν (ordinalSet ν) (ordinalSet κ) x :=
    Valid.union_chain hν ((mk_toType δ).trans_lt (lt_ord.1 hd)) (fun i => ground_valid (f i))
      (fun i j hij => ha hij)
  have hx : x ∈ (D).carrier := mem_carrier.2 ⟨Set.mem_univ _,vx⟩
  refine ⟨(D).ofMem x hx,trivial,?_⟩
  intro i z hz
  rw [(D).code_ofMem]
  exact ZFSet.mem_sUnion_of_mem hz (ZFSet.mem_range.2 ⟨i,rfl⟩)

/-- Fewer than ν names for elements of a ground set are decided simultaneously. -/
theorem decide_short_sequence {I : Type u} (hI : #I < ν) (f : I → Name (D).Condition)
    (a : ZFSet.{u}) (p : (D).Condition) (hf : ∀ i, (f i).ForcesMem (check a) p) :
    ∀ q ≤ p, ∃ r ≤ q, ∃ s : I → a.toSet, ∀ i, (f i).ForcesEq (check (s i).1) r := by
  have cl : ClosedBelow (Order.succ #I) (univ : Set (D).Condition) :=
    fun δ hδ hd => groundClosed hν δ hδ (hd.trans_le (ord_le_ord.2 (Order.succ_le_of_lt hI)))
  exact decide_checked_sequence cl le_rfl f a p hf

end
end Levy
