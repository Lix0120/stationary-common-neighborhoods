import StationaryPH.Forcing.QuotientExtension

namespace Forcing.ForcingProjection
open Set Cardinal SetFormula Extraction.InternalSets Levy
universe u
noncomputable section
variable {P Q : Type u} [Preorder P] [OrderTop P] [Preorder Q] {κ : Cardinal.{u}}
variable {M : Set ZFSet.{u}} {w : P → ZFSet.{u}} {v : Q → ZFSet.{u}}

/-- Distributivity of the quotient when the ambient model is the P-extension. -/
theorem quotient_distributive (π : ForcingProjection Q P) (dis : Descent.Distributive κ Q)
    (m : PosetIn M w) (W : ZFCMinus M) (q : PosetIn M v) (hv : Function.Injective v) (hw : Function.Injective w)
    (proj : graph v (w ∘ π.map) ∈ M) (kM : ordinalSet κ ∈ M)
    {G : Set P} (gen : GenericOver M w G) (ambient : extension M w G = Set.univ) :
    Descent.Distributive κ {x : Q // π.map x ∈ G} := by
  intro I small D lower dense x
  obtain ⟨e⟩ : Nonempty ((#I).ord.toType ≃ I) := Cardinal.eq.1 (mk_ord_toType _)
  let i : I → ZFSet.{u} := ordinalValue ∘ e.symm
  have hi : Function.Injective i := ordinalValue_injective.comp e.symm.injective
  have range_i : ZFSet.range i = ordinalSet (#I) := by
    ext z; rw [ZFSet.mem_range,ordinalSet,ZFSet.mem_range]
    exact ⟨fun ⟨a,h⟩ => ⟨e.symm a,h⟩,fun ⟨a,h⟩ => ⟨e a,by simpa [i] using h⟩⟩
  have ind : ZFSet.range i ∈ M := range_i.symm ▸ W.transitive kM
    (mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal (#I)) ((size_ordinalSet _).trans_lt small))
  let R (j : I) (q : Q) := ∃ h : π.map q ∈ G, (⟨q,h⟩ : {q // π.map q ∈ G}) ∈ D j
  let a := subsetCode (prodCode i v) {t : I × Q | R t.1 t.2}
  have atable (j t) : ZFSet.pair (i j) (v t) ∈ a ↔ R j t :=
    val_mem_subsetCode (v := prodCode i v) (a := (j,t)) (prodCode_injective hi hv)
  have down (j z t) (h : π.map z ∈ G) (hle : z ≤ t) (hd : R j t) : R j z := by
    obtain ⟨ht,dt⟩ := hd; exact ⟨h,lower j (show (⟨z,h⟩ : {q // π.map q ∈ G}) ≤ ⟨t,ht⟩ from hle) dt⟩
  have dens (j t) (ht : π.map t ∈ G) : ∃ z, π.map z ∈ G ∧ z ≤ t ∧ R j z := by
    obtain ⟨z,hle,hd⟩ := dense j ⟨t,ht⟩
    exact ⟨z.1,z.2,hle,z.2,hd⟩
  obtain ⟨z,hz,le,all⟩ := π.extension_intersection m W dis small q hv hw i ind proj gen
    ⟨a,ambient.symm ▸ trivial⟩ R atable down dens x.1 x.2
  exact ⟨⟨z,hz⟩,le,fun j => (all j).choose_spec⟩

end
end Forcing.ForcingProjection
