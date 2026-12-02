import StationaryPH.Levy.Poset

namespace Levy
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {κ ν : Cardinal.{u}}

/-- Every condition of the ground collapse has bounded first coordinates. -/
theorem Valid.bounded {p : ZFSet.{u}} (hp : Valid ν (ordinalSet ν) (ordinalSet κ) p)
    (hκ : κ.IsRegular) (hlt : ν < κ) :
    ∃ a ∈ ordinalSet κ, Valid ν (ordinalSet ν) a p := by
  let I := Shrink.{u} p.toSet
  let z := groundElement p
  have hz (i : I) : z i ∈ p := ((equivShrink _).symm i).2
  have e (i : I) : ∃ a : κ.ord.toType, ordinalValue a ∉ ordinalSet ν ∧
      ∃ j ∈ ordinalSet ν, ∃ b ∈ ordinalValue a, z i = tag (ordinalValue a) j b := by
    obtain ⟨a,ha,h⟩ := hp.entry (z i) (hz i)
    obtain ⟨t,rfl⟩ := ZFSet.mem_range.1 ha
    exact ⟨t,h⟩
  choose a ha using e
  have hs : #(range a) < (Ordinal.type ((· < ·) : κ.ord.toType → κ.ord.toType → Prop)).cof := by
    rw [Ordinal.type_toType,hκ.cof_eq]
    exact mk_range_le.trans_lt (hp.small.trans hlt)
  obtain ⟨k,hk⟩ := Ordinal.lt_cof_type hs
  refine ⟨ordinalValue k,ZFSet.mem_range.2 ⟨k,rfl⟩,hp.small,?_,hp.functional⟩
  intro x hx
  let i : I := equivShrink _ ⟨x,hx⟩
  have he : z i = x := by simp [z,i,groundElement]
  exact ⟨ordinalValue (a i),ordinalValue_mem_of_lt (hk _ ⟨i,rfl⟩),he ▸ ha i⟩

theorem size_product_le (a b : ZFSet.{u}) : size (ZFSet.prod a b) ≤ size a * size b := by
  have h := card_range_le (prodCode (groundElement a) (groundElement b))
  simpa only [range_prodCode,range_groundElement,mk_prod,lift_id] using h

theorem size_powerset_le (a : ZFSet.{u}) : size (ZFSet.powerset a) ≤ 2 ^ size a := by
  let f (i : Shrink.{u} (ZFSet.powerset a).toSet) := {j : Shrink.{u} a.toSet | groundElement a j ∈ groundElement (ZFSet.powerset a) i}
  have h (i : Shrink.{u} (ZFSet.powerset a).toSet) : groundElement (ZFSet.powerset a) i ⊆ a :=
    ZFSet.mem_powerset.1 ((equivShrink _).symm i).2
  have inj : Function.Injective f := by
    intro i j he
    apply (equivShrink _).symm.injective
    apply Subtype.ext
    apply ZFSet.ext; intro z
    by_cases hz : z ∈ a
    · let ξ := equivShrink a.toSet ⟨z,hz⟩
      have hz' : groundElement a ξ = z := by simp [ξ,groundElement]
      have e := Set.ext_iff.1 he ξ
      change groundElement a ξ ∈ groundElement (ZFSet.powerset a) i ↔ groundElement a ξ ∈ groundElement (ZFSet.powerset a) j at e
      rwa [hz'] at e
    · exact ⟨fun H => (hz (h i H)).elim,fun H => (hz (h j H)).elim⟩
  exact (mk_le_of_injective inj).trans_eq mk_set

/-- The conditions in P whose first coordinates are below a. -/
def stage (P : ZFSet.{u}) (ν : Cardinal.{u}) (a : ZFSet.{u}) :=
  P.sep (Valid ν (ordinalSet ν) a)

theorem size_stage_lt (hκ : κ.IsInaccessible) (hlt : ν < κ) {a : ZFSet.{u}} (ha : a ∈ ordinalSet κ) (P : ZFSet.{u}) :
    size (stage P ν a) < κ := by
  have small := size_lt_of_mem ha
  have ht := ((ordinalSet_isOrdinal κ).mem ha).isTransitive
  have sub : stage P ν a ⊆ ZFSet.powerset (block ν a a) := by
    intro p hp; apply ZFSet.mem_powerset.2; intro z hz
    obtain ⟨b,hb,_,i,hi,c,hc,rfl⟩ := (ZFSet.mem_sep.1 hp).2.entry _ hz
    exact (tag_mem_block hi (ht b hb hc)).2 hb
  have h₁ : size (ZFSet.prod a (ordinalSet ν)) < κ :=
    (size_product_le _ _).trans_lt (mul_lt_of_lt hκ.1.le small ((size_ordinalSet ν).trans_lt hlt))
  exact (size_mono sub).trans_lt ((size_powerset_le _).trans_lt
    (hκ.2.2.two_power_lt ((size_product_le _ _).trans_lt (mul_lt_of_lt hκ.1.le h₁ small))))

end
end Levy
