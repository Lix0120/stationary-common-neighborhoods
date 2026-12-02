import StationaryPH.Square.Product
import StationaryPH.Square.RudModel
import StationaryPH.Forcing.RegularPreservation
import StationaryPH.Levy.Successor

namespace Square.Constructible
open Set Cardinal Extraction Extraction.InternalSets Forcing Forcing.SetFormula FirstOrder
universe u
noncomputable section

theorem ordinalSet_mem (κ : Cardinal.{u}) : Levy.ordinalSet κ ∈ universeL := by
  have h := ordinal_rank_eq (Levy.ordinalSet_isOrdinal κ)
  rw [← h]
  exact ordinal_mem_universeL _

theorem isCardinalIn (κ : Cardinal.{u}) : Levy.IsCardinalIn universeL (Levy.ordinalSet κ) :=
  Levy.ordinalSet_isCardinalIn _ _ (ordinalSet_mem κ)

/-- Every ambient regular cardinal is regular in L. The cofinal
maps in the definition of regularity in L have graphs in L. -/
theorem regularIn {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    regularOrdinalF.Realize (fun _ => (⟨Levy.ordinalSet κ,ordinalSet_mem κ⟩ : universeL)) := by
  classical
  apply (realize_regularOrdinalF universeL_transitive _).2
  intro d hd g
  obtain ⟨a,ha⟩ := ZFSet.mem_range.1 hd
  let K := κ.ord.toType
  haveI : Infinite K := infinite_iff.2 (by simpa only [K,mk_ord_toType] using hκ.1)
  let v : Iio a → K := fun x => Function.invFun (ordinalValue (K := K)) (valueAt g.1 (ordinalValue x.1))
  obtain ⟨b,hb⟩ := exists_strict_bound hκ (mk_range_le.trans_lt (mk_Iio_ord_toType a) : #(range v) < κ)
  refine ⟨ordinalValue b,ZFSet.mem_range.2 ⟨b,rfl⟩,?_⟩
  intro i hi hy
  obtain ⟨j,hj,hji⟩ := mem_ordinalValue_iff.1 (ha.symm ▸ hi)
  obtain ⟨y,hy⟩ := ZFSet.mem_range.1 hy
  let x : Iio a := ⟨j,hj⟩
  have e : v x = y := by
    change Function.invFun (ordinalValue (K := K)) (valueAt g.1 (ordinalValue j)) = y
    rw [hji,← hy,Function.leftInverse_invFun ordinalValue_injective]
  exact hy ▸ ordinalValue_mem_of_lt (hb _ ⟨x,e⟩)

theorem hasPowerSet : Levy.HasPowerSet universeL.{u} := fun _ => powerSet

/-- The external hypotheses at ω₂ and ω₅ in Shelah–Stanley, Proposition 6.1.
Each ordinal is a regular cardinal in L and fails square in V. -/
theorem corollary_8_5_regular_no_square
    (ph : Partition.PH ((ℵ_ 2 : Cardinal.{u}).ord.toType × (ℵ_ 5 : Cardinal.{u}).ord.toType) 1 ℕ) :
    ∀ n ∈ ({2,5} : Set ℕ), let κ : Cardinal.{u} := ℵ_ (n : Ordinal);
      Levy.IsCardinalIn universeL (Levy.ordinalSet κ) ∧
      regularOrdinalF.Realize (fun _ => (⟨Levy.ordinalSet κ,ordinalSet_mem κ⟩ : universeL)) ∧
      (ℵ_ 1 : Cardinal.{u}) < κ ∧ κ.IsRegular ∧ ¬ OnLimits κ := by
  obtain ⟨h₂,h₅⟩ := corollary_8_5_no_square ph
  intro n hn
  have reg := Levy.aleph_nat_regular.{u} n
  refine ⟨isCardinalIn _,regularIn reg,?_,reg,?_⟩
  · apply aleph_lt_aleph.2; rcases hn with rfl | rfl <;> norm_num
  · rcases hn with rfl | rfl
    · exact h₂
    · exact h₅

end
end Square.Constructible
