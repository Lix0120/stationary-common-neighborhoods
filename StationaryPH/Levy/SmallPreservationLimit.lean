import StationaryPH.Levy.SmallPreservationPower
import StationaryPH.Levy.Agreement

namespace Levy
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {P : Type u} [Preorder P] [OrderTop P] {w : P → ZFSet.{u}} {G : Set P}
variable {κ ν Λ : Cardinal.{u}}

theorem size_le_of_hereditary {A : ZFSet.{u}} (hA : Hereditary V (vertex κ) A) : size A ≤ κ := by
  obtain ⟨S,_,f,_,_,⟨a,ha⟩,ht⟩ := hA
  have rep (j : Shrink.{u} A.toSet) := ht a (groundElement A j) (ha.symm ▸ ((equivShrink _).symm j).2)
  choose t he using rep
  have h : Function.Injective t := fun x y e => (equivShrink _).symm.injective
    (Subtype.ext ((he x).symm.trans (e ▸ he y)))
  exact (mk_le_of_injective (Subtype.val_injective.comp h)).trans_eq (mk_ord_toType κ)

/-- A forcing of size less than Λ preserves the strong limit property of Λ. -/
theorem strongLimitIn_extension (m : ZFCMinus V) (powers : HasPowerSet V) (p : PosetIn V w)
    (hw : Function.Injective w) (gen : GenericOver V w G) (H : StrongLimitIn V Λ)
    (hΛ : ℵ₀ ≤ Λ) (hd : ordinalSet Λ ∈ V) (hp : size (ZFSet.range w) < Λ) :
    StrongLimitIn (extension V w G) Λ := by
  let W := extension V w G
  have wm := p.extension_zfc m hw gen
  have wp := extension_powerSet m powers p hw gen
  have ground := ground_subset_extension m (p.conditions ⊤) (SetFormula.GenericOver.top_mem gen p)
  intro a ha
  let v := groundElement a
  have hA : ZFSet.range v ∈ V := (range_groundElement a).symm ▸ m.transitive hd ha
  have hcheck := m.checkImage_mem (p.conditions ⊤) v hA
  have hs : size (powerIn W a) < Λ := by
    rw [← range_groundElement a]
    apply (size_powerIn_extension_le m p hw gen v hA).trans_lt
    apply H.power_small m (m.prod_mem hcheck p.carrier)
    exact (size_product_le _ _).trans_lt (mul_lt_of_lt hΛ ((card_range_le _).trans_lt (size_lt_of_mem ha)) hp)
  let A := powerIn W a
  obtain ⟨o,ho,e,hg⟩ := wm.wellOrder ⟨A,wp a (ground (m.transitive hd ha))⟩
  have ecard : size o.1 = size A := mk_congr (((equivShrink _).symm.trans e).trans (equivShrink _))
  refine ⟨o.1,mem_of_ordinal_of_size_lt ho (ecard ▸ hs),_,hg,?_,?_,?_,?_⟩
  · intro z hz; obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hz
    exact ZFSet.pair_mem_prod.2 ⟨i.2,(e i).2⟩
  · intro i x y hx hy
    obtain ⟨j,hj,ex⟩ := pair_mem_graph.1 hx
    obtain ⟨k,hk,ey⟩ := pair_mem_graph.1 hy
    have h : j = k := Subtype.ext (hj.trans hk.symm)
    exact ex.symm.trans (h ▸ ey)
  · intro i hi
    let j : o.1.toSet := ⟨i,hi⟩
    exact ⟨_,(e j).2,pair_mem_graph.2 ⟨j,rfl,rfl⟩⟩
  · intro x hx
    let i := e.symm ⟨x,hx⟩
    exact ⟨_,i.2,pair_mem_graph.2 ⟨i,rfl,by simp [i]⟩⟩

/-- The power-set equality at κ and the strong limit property at Λ after the first collapse in Corollary 8.4. -/
theorem smallCollapse_cardinalArithmetic (m : ZFCMinus V) (powers : HasPowerSet V)
    (hk : κ.IsRegular) (hv : ℵ₀ ≤ ν) (hνκ : ν < κ) (hκΛ : κ < Λ)
    (kV : ordinalSet κ ∈ V) (lV : ordinalSet Λ ∈ V)
    (sk : StrongLimitIn V κ) (sl : StrongLimitIn V Λ) :
    let D := collapse m ν (aleph0_pos.trans_le hv) (ordinalSet ν) (ordinalSet κ)
    ∀ (G : Set D.Condition), GenericOver V D.code G →
      size (powerIn (extension V D.code G) (ordinalSet κ)) = size (powerIn V (ordinalSet κ)) ∧
      StrongLimitIn (extension V D.code G) Λ := by
  intro D G gen
  have nV := m.transitive kV (mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal ν) ((size_ordinalSet ν).trans_lt hνκ))
  have hp : D.carrier ∈ V := carrier_mem m powers nV nV kV
  have hH : Hereditary V (vertex κ) (ZFSet.range D.code) := by
    rw [D.range_code]
    exact hereditary_conditions_in m sk hk hνκ kV hp (fun _ hx => (mem_carrier.1 hx).2)
  let p := D.posetIn m hp
  exact ⟨size_powerIn_extension_eq m p D.code_injective gen hk.1 kV hH,
    strongLimitIn_extension m powers p D.code_injective gen sl (hk.1.trans hκΛ.le) lV
      ((size_le_of_hereditary hH).trans_lt hκΛ)⟩

end
end Levy
