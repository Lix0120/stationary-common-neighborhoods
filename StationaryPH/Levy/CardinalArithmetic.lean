import StationaryPH.Levy.Agreement
import StationaryPH.Levy.ChainCondition

namespace Levy
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {ν κ : Cardinal.{u}}

/-- The κ-chain condition using the strong limit hypothesis in V. -/
theorem chainCondition_in (v : ZFCMinus V) (pw : HasPowerSet V) (H : StrongLimitIn V κ)
    (hκ : κ.IsRegular) (hν : ν.IsRegular) (hlt : ν < κ) (hk : ordinalSet κ ∈ V)
    (seq : HasOrdinalSequences V ν κ) (A : Set (groundPoset ν κ hν.1).Condition)
    (hA : IsAntichain Compatible A) : #A < κ :=
  chainCondition_of_stages hκ hν hlt (fun a => (below_le_stage a).trans_lt
    (stage_small_in v H hκ.1 hlt hk ((ground_mem_iff_sequences v pw hκ hk hlt).2 seq)
      (ZFSet.mem_range.2 ⟨a,rfl⟩))) A hA

/-- In the extension, θ raised to powers less than ν is still less than κ.
All the graphs inject into the single ground power set of ν × θ. -/
theorem powerlt_of_ordinalSequences (v : ZFCMinus V) (H : StrongLimitIn V κ) (hκ : ℵ₀ ≤ κ)
    (hlt : ν < κ) (hk : ordinalSet κ ∈ V) (seq : HasOrdinalSequences V ν κ)
    {θ : Cardinal.{u}} (hθ : θ < κ) : θ ^< ν < κ := by
  let T := ZFSet.prod (ordinalSet ν) (ordinalSet θ)
  have mem {σ : Cardinal.{u}} (h : σ < κ) : ordinalSet σ ∈ V :=
    v.transitive hk (mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal σ) ((size_ordinalSet σ).trans_lt h))
  have ht : T ∈ V := v.prod_mem (mem hlt) (mem hθ)
  have small : size T < κ := (size_product_le _ _).trans_lt (by
    rw [size_ordinalSet,size_ordinalSet]; exact mul_lt_of_lt hκ hlt hθ)
  apply lt_of_le_of_lt (powerlt_le.2 ?_) (H.power_small v ht small)
  intro ξ hξ
  let dom := Ordinal.principalSegToType (ord_lt_ord.2 hξ)
  let cod := Ordinal.principalSegToType (ord_lt_ord.2 hθ)
  let g (f : ξ.ord.toType → θ.ord.toType) := graph (vertex ξ) (vertex θ ∘ f)
  have hm (f) : g f ∈ V := by
    have hg := seq ξ.ord (ord_lt_ord.2 hξ) (fun i => cod (f i))
    simpa only [g,vertex,Function.comp_def,ordinalValue_principal] using hg
  let inj (f : ξ.ord.toType → θ.ord.toType) : (powerIn V T).toSet :=
    ⟨g f,(mem_powerIn (V := V) (a := T)).2 ⟨by
      intro z hz; obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hz
      exact ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_range.2 ⟨dom i,ordinalValue_principal dom i⟩,ZFSet.mem_range.2 ⟨f i,rfl⟩⟩,
      hm f⟩⟩
  have hi : Function.Injective inj := by
    intro f g' he
    have eq : g f = g g' := congrArg Subtype.val he
    funext i
    apply ordinalValue_injective
    exact (valueAt_graph (f := vertex θ ∘ f) ordinalValue_injective i).symm.trans
      ((congrArg (fun t => valueAt t (vertex ξ i)) eq).trans (valueAt_graph ordinalValue_injective i))
  simpa only [mk_arrow,lift_id,mk_ord_toType] using mk_le_of_injective ((equivShrink _).injective.comp hi)

end
end Levy
