import StationaryPH.Forcing.HereditaryOperations
import Mathlib.SetTheory.Cardinal.Cofinality

namespace Levy
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section

abbrev size (a : ZFSet.{u}) := #(Shrink.{u} a.toSet)
abbrev ordinalSet (κ : Cardinal.{u}) := ZFSet.range (ordinalValue (K := κ.ord.toType))

theorem size_mono {a b : ZFSet.{u}} (h : a ⊆ b) : size a ≤ size b := by
  let f (x : a.toSet) : b.toSet := ⟨x.1,h x.2⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun z : b.toSet => z.1) he)
  exact mk_le_of_injective ((equivShrink b.toSet).injective.comp (hf.comp (equivShrink a.toSet).symm.injective))

theorem size_range {I : Type u} {f : I → ZFSet.{u}} (h : Function.Injective f) : size (ZFSet.range f) = #I := by
  apply le_antisymm (card_range_le f)
  let g (i : I) : (ZFSet.range f).toSet := ⟨f i,ZFSet.mem_range.2 ⟨i,rfl⟩⟩
  exact mk_le_of_injective (f := equivShrink _ ∘ g) ((equivShrink _).injective.comp (fun _ _ he => h (congrArg Subtype.val he)))

theorem size_ordinalSet (κ : Cardinal.{u}) : size (ordinalSet κ) = κ :=
  (size_range ordinalValue_injective).trans (mk_ord_toType κ)

theorem ordinalSet_isOrdinal (κ : Cardinal.{u}) : (ordinalSet κ).IsOrdinal := by
  simpa only [ordinalSet,range_eq_subsetCode] using (carrier_isOrdinal (K := κ.ord.toType))

theorem size_lt_of_mem {ν : Cardinal.{u}} {a : ZFSet.{u}} (h : a ∈ ordinalSet ν) : size a < ν := by
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 h
  let f (j : Iio i) := ordinalValue j.1
  have he : ordinalValue i = ZFSet.range f := by
    apply ZFSet.ext; intro z; rw [mem_ordinalValue_iff,ZFSet.mem_range]
    exact ⟨fun ⟨a,ha,h⟩ => ⟨⟨a,ha⟩,h⟩,fun ⟨a,h⟩ => ⟨a.1,a.2,h⟩⟩
  rw [he]; exact (card_range_le f).trans_lt (mk_Iio_ord_toType i)

theorem mem_of_ordinal_of_size_lt {ν : Cardinal.{u}} {a : ZFSet.{u}} (ha : a.IsOrdinal) (h : size a < ν) :
    a ∈ ordinalSet ν := by
  by_contra hn
  exact (not_le_of_gt h) (size_ordinalSet ν ▸ size_mono ((ha.not_mem_iff_subset (ordinalSet_isOrdinal ν)).1 hn))

/-- A function on an ordinal below ν covers p. -/
def sizeLTF {α : Type} (p d : α) : Fml α :=
  exIn d fun i o => exSets fun j g => allIn (j (i p)) fun k x => exIn (k (j o)) fun l a =>
    isValue (l x) (l (k g)) a

/-- Every transitive model with Choice containing ν computes correctly which of its sets have size <ν. -/
theorem realize_sizeLTF {M : Set ZFSet.{u}} {ν : Cardinal.{u}} (modM : ZFCMinus M)
    {α : Type} (ρ : α → M) (p d : α) (hd : (ρ d).1 = ordinalSet ν) :
    (sizeLTF p d).Realize ρ ↔ size (ρ p).1 < ν := by
  simp only [sizeLTF,realize_exIn modM.transitive,realize_exSets,realize_allIn modM.transitive,
    realize_isValue modM.transitive,extend,Sum.elim_inl,Sum.elim_inr,hd,exists_prop]
  constructor
  · rintro ⟨o,ho,g,H⟩
    have hex (x : (ρ p).1.toSet) : ∃ a : o.toSet, x.1 = valueAt g.1 a.1 := by
      obtain ⟨a,ha,he⟩ := H x.1 x.2; exact ⟨⟨a,ha⟩,he⟩
    choose f hf using hex
    have hi : Function.Injective f := fun x y he => Subtype.ext ((hf x).trans (he ▸ (hf y).symm))
    exact (mk_le_of_injective ((equivShrink _).injective.comp (hi.comp (equivShrink _).symm.injective))).trans_lt (size_lt_of_mem ho)
  · intro h
    obtain ⟨o,ho,e,hg⟩ := modM.wellOrder (ρ p)
    have hsize : size o.1 = size (ρ p).1 := Cardinal.mk_congr (((equivShrink _).symm.trans e).trans (equivShrink _))
    refine ⟨o.1,mem_of_ordinal_of_size_lt ho (hsize ▸ h),⟨_,hg⟩,?_⟩
    intro x hx
    let i := e.symm ⟨x,hx⟩
    refine ⟨i.1,i.2,?_⟩
    rw [valueAt_graph (f := fun a => (e a).1) Subtype.val_injective i]
    exact (congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)).symm

end
end Levy
