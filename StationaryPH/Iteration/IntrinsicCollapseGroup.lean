import StationaryPH.Iteration.IntrinsicCollapse
import StationaryPH.Threading.Names.Coefficients

namespace Threading.GroupIn
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets Levy
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {κ : Cardinal.{u}} {A : Type u} [AddCommGroup A]

/-- An ordinal presentation in V for a group in V of cardinality below κ. -/
theorem ordinal_presentation (v : ZFCMinus V) (b : GroupIn V A) (hs : #A < κ) :
    ∃ c : A ↪ ZFSet.{u}, (∀ a, c a ∈ ordinalSet κ) ∧ ZFSet.range c ∈ V ∧ Material.groupSub c ∈ V := by
  obtain ⟨o,ho,e,he⟩ := v.wellOrder ⟨_,b.carrier⟩
  let t (a : A) : (ZFSet.range b.code).toSet := ⟨b.code a,ZFSet.mem_range.2 ⟨a,rfl⟩⟩
  let c : A ↪ ZFSet.{u} := ⟨fun a => (e.symm (t a)).1,fun _ _ h => b.code.injective
    (congrArg Subtype.val (e.symm.injective (Subtype.ext h)))⟩
  have card : size o.1 = size (ZFSet.range b.code) := mk_congr (((equivShrink _).symm.trans e).trans (equivShrink _))
  have ok := mem_of_ordinal_of_size_lt ho (card.trans_lt ((size_range b.code.injective).trans_lt hs))
  have ran : ZFSet.range c = o.1 := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_range]
    refine ⟨fun ⟨a,h⟩ => h ▸ (e.symm (t a)).2,?_⟩
    intro hz
    let i : o.1.toSet := ⟨z,hz⟩
    obtain ⟨a,ha⟩ := ZFSet.mem_range.1 (e i).2
    have h : t a = e i := Subtype.ext ha
    exact ⟨a,congrArg Subtype.val ((congrArg e.symm h).trans (e.symm_apply_apply i))⟩
  let g := graph Subtype.val (fun i : o.1.toSet => (e i).1)
  have ev (a : A) : inverseValueAt g (b.code a) = c a := by
    have eq : (e (e.symm (t a))).1 = b.code a := congrArg Subtype.val (e.apply_symm_apply (t a))
    exact eq ▸ inverseValueAt_graph (v := Subtype.val) (f := fun i => (e i).1) (Subtype.val_injective.comp e.injective) (e.symm (t a))
  let old (ab : A × A) := ZFSet.pair (prodCode b.code b.code ab) (b.code (ab.1-ab.2))
  let x := Term.input (W := V) (v := old)
  let f := fun {a : A × A → ZFSet.{u}} (h : Term V old a) => Term.inv (.param (show g ∈ V from he)) h
  have new := v.termImage_mem (show ZFSet.range old ∈ V from b.sub) (((f x.first.first).pair (f x.first.second)).pair (f x.second))
  exact ⟨c,fun a => (ordinalSet_isOrdinal κ).mem_trans (e.symm (t a)).2 ok,ran.symm ▸ o.2,
    by simpa only [old,prodCode,firstCoord_pair,secondCoord_pair,ev] using new⟩

end
end Threading.GroupIn
