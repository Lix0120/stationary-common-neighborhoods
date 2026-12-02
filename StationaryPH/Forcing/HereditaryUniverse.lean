import StationaryPH.Forcing.HereditaryFormula

namespace Forcing.SetFormula
open Set Cardinal Extraction.InternalSets
universe u

/-- The internal definition of H(κ⁺) in the universe. -/
theorem hereditarySets_univ (κ : Cardinal.{u}) :
    hereditarySets Set.univ κ.ord.toType = {x | HasHereditarySizeLE κ x} := by
  ext x
  constructor
  · rintro ⟨S,_,f,_,_,⟨i,rfl⟩,ht⟩
    refine ⟨ZFSet.range f,?_,ZFSet.mem_range.2 ⟨i,rfl⟩,
      (card_range_le f).trans ((mk_set_le S).trans_eq (mk_ord_toType κ))⟩
    intro y hy z hz
    obtain ⟨j,rfl⟩ := ZFSet.mem_range.1 hy
    exact ZFSet.mem_range.2 (ht j z hz)
  · rintro ⟨T,ht,hx,hs⟩
    obtain ⟨e⟩ : Nonempty (Shrink.{u} T.toSet ↪ κ.ord.toType) := (Cardinal.le_def _ _).1 (hs.trans_eq (mk_ord_toType κ).symm)
    let g := (Equiv.ofInjective e e.injective).symm.trans (equivShrink T.toSet).symm
    let f (i : range e) := (g i).1
    have sur (y) (hy : y ∈ T) : ∃ i, f i = y := ⟨g.symm ⟨y,hy⟩,congrArg Subtype.val (g.apply_symm_apply _)⟩
    exact ⟨range e,trivial,f,Subtype.val_injective.comp g.injective,trivial,sur _ hx,fun i z hz => sur z (ht _ (g i).2 hz)⟩

end Forcing.SetFormula
