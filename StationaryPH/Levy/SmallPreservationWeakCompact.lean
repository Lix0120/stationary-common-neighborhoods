import StationaryPH.Levy.SmallPreservationModel
import StationaryPH.Levy.SmallPreservationCard

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {κ Λ ν : Cardinal.{u}} {P : Type u} [Preorder P] [OrderTop P]
variable {w : P → ZFSet.{u}} {G : Set P}

/-- A forcing in H(κ⁺) preserves the ground weak compactness of Λ whenever κ < Λ. -/
theorem WeaklyCompactIn.extension_of_hereditaryLT (R : WeaklyCompactIn V Λ) (v : ZFCMinus V)
    (pw : HasPowerSet V) (hΛ : Λ.IsRegular) (hu : ℵ₀ < Λ) (p : PosetIn V w) (hw : Function.Injective w)
    (hs : HereditarilyLT Λ (ZFSet.range w)) (gen : GenericOver V w G) :
    WeaklyCompactIn (extension V w G) Λ := by
  let W := extension V w G
  have hP := hs.internal v hΛ.1 R.mem p.carrier
  have q := p.hereditary v hΛ.1 R.mem hP
  have h := hereditaryExtension_eq hΛ.1 hw v p R.mem hP gen
  refine ⟨ground_subset_extension v (p.conditions ⊤) (gen.top_mem p) R.mem,
    strongLimitIn_extension v pw p hw gen R.strongLimit hΛ.1 R.mem hs.self,?_⟩
  intro x hx
  obtain ⟨τ,hτ,val⟩ := (Set.ext_iff.1 h x).2 hx
  have pair := hereditary_pair v hΛ.1 R.mem q.carrier q.order
  obtain ⟨B,hB⟩ := R.models _ (hereditary_pair v hΛ.1 R.mem pair hτ)
  have b₀ := B.model.transitive hB (ZFSet.mem_pair.2 (Or.inl rfl))
  have bc := B.model.transitive b₀ (ZFSet.mem_pair.2 (Or.inl rfl))
  have bo := B.model.transitive b₀ (ZFSet.mem_pair.2 (Or.inr rfl))
  have bτ := B.model.transitive hB (ZFSet.mem_pair.2 (Or.inr rfl))
  let pM : PosetIn B.carrier.toSet w := ⟨fun p => B.model.transitive bc (ZFSet.mem_range.2 ⟨p,rfl⟩),bc,bo⟩
  obtain ⟨i,hi⟩ := B.cardinality
  obtain ⟨B',hB'⟩ := B.extension_of_hereditaryLT v hΛ hu p pM hw hs gen (fun _ hS e =>
    extension_enumeration v B.mem_ground B.model B.kappa_mem i hi p pM hw gen hS e)
  exact ⟨B',show x ∈ B'.carrier.toSet from hB'.symm ▸ (show x ∈ extension B.carrier.toSet w G from ⟨τ,bτ,val⟩)⟩

theorem WeaklyCompactIn.small_extension (R : WeaklyCompactIn V Λ) (v : ZFCMinus V)
    (pw : HasPowerSet V) (hΛ : Λ.IsRegular) (hk : ℵ₀ ≤ κ) (hlt : κ < Λ)
    (_kV : ordinalSet κ ∈ V) (p : PosetIn V w) (hw : Function.Injective w)
    (hs : Hereditary V (vertex κ) (ZFSet.range w)) (gen : GenericOver V w G) :
    WeaklyCompactIn (extension V w G) Λ :=
  R.extension_of_hereditaryLT v pw hΛ (hk.trans_lt hlt) p hw (.of_hereditary hlt hs) gen

/-- The first collapse in Corollary 8.4 preserves the weak compactness of Λ and the size of the ground power set of κ. -/
theorem smallCollapse_preservation (v : ZFCMinus V) (pw : HasPowerSet V)
    (R : WeaklyCompactIn V Λ) (kV : ordinalSet κ ∈ V) (sk : StrongLimitIn V κ)
    (hk : κ.IsRegular) (hΛ : Λ.IsRegular) (hν : ℵ₀ ≤ ν) (hνκ : ν < κ) (hκΛ : κ < Λ) :
    let D := collapse v ν (aleph0_pos.trans_le hν) (ordinalSet ν) (ordinalSet κ)
    ∀ (G : Set D.Condition), GenericOver V D.code G →
      WeaklyCompactIn (extension V D.code G) Λ ∧
      size (powerIn (extension V D.code G) (ordinalSet κ)) = size (powerIn V (ordinalSet κ)) := by
  intro D G gen
  have nV := v.transitive kV (mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal ν) ((size_ordinalSet ν).trans_lt hνκ))
  have hp : D.carrier ∈ V := carrier_mem v pw nV nV kV
  have hH : Hereditary V (vertex κ) (ZFSet.range D.code) := by
    rw [D.range_code]
    exact hereditary_conditions_in v sk hk hνκ kV hp (fun _ hx => (mem_carrier.1 hx).2)
  let p := D.posetIn v hp
  exact ⟨R.small_extension v pw hΛ hk.1 hκΛ kV p D.code_injective hH gen,
    size_powerIn_extension_eq v p D.code_injective gen hk.1 kV hH⟩

end
end Levy
