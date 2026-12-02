import StationaryPH.Levy.Conditions
import StationaryPH.Forcing.ElementaryLift

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section

/-- The set of conditions of the collapse on [l,h) computed in M. -/
def carrier (M : Set ZFSet.{u}) (ν : Cardinal.{u}) (l h : ZFSet.{u}) : ZFSet.{u} :=
  (ZFSet.powerset (block ν h (ZFSet.sUnion h))).sep fun p => p ∈ M ∧ Valid ν l h p

@[simp] theorem mem_carrier {M : Set ZFSet.{u}} {ν : Cardinal.{u}} {l h p : ZFSet.{u}} :
    p ∈ carrier M ν l h ↔ p ∈ M ∧ Valid ν l h p := by
  rw [carrier,ZFSet.mem_sep,ZFSet.mem_powerset]
  refine ⟨And.right,fun H => ⟨?_,H⟩⟩
  intro z hz
  obtain ⟨a,ha,_,i,hi,b,hb,rfl⟩ := H.2.entry z hz
  exact (tag_mem_block hi (ZFSet.mem_sUnion_of_mem hb ha)).2 ha

theorem Valid.empty {ν : Cardinal.{u}} (hν : 0 < ν) (l h : ZFSet.{u}) : Valid ν l h ∅ := by
  have hs : size (∅ : ZFSet.{u}) = 0 := mk_eq_zero_iff.2
    ⟨fun i => ZFSet.not_mem_empty _ ((equivShrink _).symm i).2⟩
  exact ⟨hs ▸ hν,fun _ hz => (ZFSet.not_mem_empty _ hz).elim,fun _ _ _ hz => (ZFSet.not_mem_empty _ hz).elim⟩

structure Poset where
  carrier : ZFSet.{u}
  empty_mem : ∅ ∈ carrier

def collapse {M : Set ZFSet.{u}} (modM : ZFCMinus M) (ν : Cardinal.{u}) (hν : 0 < ν)
    (l h : ZFSet.{u}) : Poset.{u} := ⟨carrier M ν l h,mem_carrier.2 ⟨modM.empty_mem,Valid.empty hν l h⟩⟩

namespace Poset
variable (D : Poset.{u})

/-- Material conditions with the reverse inclusion order. -/
structure Condition (D : Poset.{u}) : Type u where
  index : Shrink.{u} D.carrier.toSet

def code (p : D.Condition) : ZFSet.{u} := groundElement D.carrier p.index
def ofMem (p : ZFSet.{u}) (hp : p ∈ D.carrier) : D.Condition := ⟨equivShrink _ ⟨p,hp⟩⟩
@[simp] theorem code_ofMem (p : ZFSet.{u}) (hp : p ∈ D.carrier) : D.code (D.ofMem p hp) = p := by
  simp [code,ofMem,groundElement]
theorem code_mem (p : D.Condition) : D.code p ∈ D.carrier := ((equivShrink _).symm p.index).2
theorem code_injective : Function.Injective D.code := by
  rintro ⟨p⟩ ⟨q⟩ h
  exact congrArg Condition.mk ((equivShrink _).symm.injective (Subtype.ext h))

@[simp] theorem range_code : ZFSet.range D.code = D.carrier := by
  apply ZFSet.ext; intro z; rw [ZFSet.mem_range]
  exact ⟨fun ⟨p,h⟩ => h ▸ D.code_mem p,fun hz => ⟨D.ofMem z hz,D.code_ofMem z hz⟩⟩

instance : PartialOrder D.Condition where
  le p q := D.code q ⊆ D.code p
  le_refl _ := fun _ h => h
  le_trans _ _ _ h₁ h₂ := fun _ hz => h₁ (h₂ hz)
  le_antisymm p q hp hq := D.code_injective (ZFSet.ext fun z => ⟨fun hz => hq hz,fun hz => hp hz⟩)

instance : OrderTop D.Condition where
  top := D.ofMem ∅ D.empty_mem
  le_top := by intro p; change D.code (D.ofMem ∅ D.empty_mem) ⊆ _; rw [D.code_ofMem]; exact fun z hz => (ZFSet.not_mem_empty z hz).elim

@[simp] theorem code_top : D.code ⊤ = ∅ := D.code_ofMem _ _

def orderPairF {α : Type} (z c : α) : Fml α :=
  exIn c fun i a => exIn (i c) fun j b => isPair (j (i z)) (j a) b ⊓ isSubset b (j a)

theorem realize_orderPairF {M : Set ZFSet.{u}} (modM : ZFCMinus M) {α : Type} (ρ : α → M) (z c : α) :
    (orderPairF z c).Realize ρ ↔ ∃ a ∈ (ρ c).1, ∃ b ∈ (ρ c).1, (ρ z).1 = ZFSet.pair a b ∧ b ⊆ a := by
  simp only [orderPairF,realize_exIn modM.transitive,Language.Formula.realize_inf,realize_isPair modM.transitive,
    realize_isSubset modM.transitive,extend,Sum.elim_inl,Sum.elim_inr,exists_prop]

theorem mem_orderCode (z : ZFSet.{u}) : z ∈ orderCode D.code ↔
    ∃ a ∈ D.carrier, ∃ b ∈ D.carrier, z = ZFSet.pair a b ∧ b ⊆ a := by
  rw [orderCode,mem_subsetCode]
  constructor
  · rintro ⟨⟨a,b⟩,hle,rfl⟩
    exact ⟨_,D.code_mem a,_,D.code_mem b,rfl,hle⟩
  · rintro ⟨a,ha,b,hb,rfl,hle⟩
    refine ⟨(D.ofMem a ha,D.ofMem b hb),?_,?_⟩
    · change D.code (D.ofMem b hb) ⊆ D.code (D.ofMem a ha)
      simpa using hle
    · simp [prodCode]

theorem posetIn {M : Set ZFSet.{u}} (modM : ZFCMinus M) (hD : D.carrier ∈ M) : PosetIn M D.code := by
  let P := fun z => ∃ a ∈ D.carrier, ∃ b ∈ D.carrier, z = ZFSet.pair a b ∧ b ⊆ a
  have he : orderCode D.code = (ZFSet.prod D.carrier D.carrier).sep P := by
    apply ZFSet.ext; intro z; rw [D.mem_orderCode,ZFSet.mem_sep]; refine ⟨fun H => ⟨?_,H⟩,And.right⟩
    obtain ⟨a,ha,b,hb,rfl,_⟩ := H
    exact ZFSet.pair_mem_prod.2 ⟨ha,hb⟩
  refine ⟨fun p => modM.transitive hD (D.code_mem p),D.range_code ▸ hD,he ▸ ?_⟩
  exact modM.sep_mem modM.transitive (orderPairF (Sum.inl ()) (Sum.inr ())) (fun _ => ⟨_,hD⟩)
    (modM.prod_mem hD hD) P (fun _ _ => realize_orderPairF modM _ _ _)

end Poset
end
end Levy
