import StationaryPH.Shioya.Boolean

namespace Shioya
open Set Cardinal Forcing
universe u
noncomputable section

/-- A material carrier and its order relation. -/
structure PosetCode where
  carrier : ZFSet.{u}
  relation : ZFSet.{u}
  graph : relation ⊆ carrier.prod carrier
  refl : ∀ x ∈ carrier, ZFSet.pair x x ∈ relation
  trans : ∀ x ∈ carrier, ∀ y ∈ carrier, ∀ z ∈ carrier,
    ZFSet.pair x y ∈ relation → ZFSet.pair y z ∈ relation → ZFSet.pair x z ∈ relation
  antisymm : ∀ x ∈ carrier, ∀ y ∈ carrier,
    ZFSet.pair x y ∈ relation → ZFSet.pair y x ∈ relation → x = y

namespace PosetCode
structure Point (P : PosetCode.{u}) : Type u where
  index : Shrink.{u} P.carrier.toSet

def Point.code {P : PosetCode.{u}} (p : P.Point) := groundElement P.carrier p.index

theorem Point.mem {P : PosetCode.{u}} (p : P.Point) : p.code ∈ P.carrier :=
  ((equivShrink _).symm p.index).prop

instance (P : PosetCode.{u}) : PartialOrder P.Point where
  le p q := ZFSet.pair p.code q.code ∈ P.relation
  le_refl p := P.refl _ p.mem
  le_trans p q r := P.trans _ p.mem _ q.mem _ r.mem
  le_antisymm p q h k := congrArg Point.mk ((equivShrink _).symm.injective
    (Subtype.ext (P.antisymm _ p.mem _ q.mem h k)))
end PosetCode

/-- A condition of the dual Shioya forcing. A bit has its Boolean value in RO(P). -/
structure Condition (κ : Cardinal.{u}) («λ» : Ordinal.{u}) where
  poset : PosetCode.{u}
  rank_lt : (ZFSet.pair poset.carrier poset.relation).rank < «λ»
  separative : Separative poset.Point
  complete : CompletelyClosed κ poset.Point
  point : poset.Point
  length : Ordinal.{u}
  length_lt : length < «λ»
  bit : length.toType → RegularOpen poset.Point

namespace Condition
variable {κ : Cardinal.{u}} {«λ» : Ordinal.{u}}
abbrev atOrdinal (a : Condition κ «λ») (i : Ordinal.{u}) (hi : i < a.length) :=
  a.bit (Ordinal.enum (α := a.length.toType) (· < ·) ⟨i, hi.trans_eq (Ordinal.type_toType _).symm⟩)

/-- The projected generic contains the target point, and the projected string is an initial segment. -/
def Extends (a b : Condition κ «λ») : Prop :=
  ∃ (π : Projection κ a.poset.Point b.poset.Point) (len : b.length ≤ a.length),
    iota a.point ≤ π.pull (iota b.point) ∧ ∀ (i : Ordinal.{u}) (hi : i < b.length),
      iota a.point ⊓ a.atOrdinal i (hi.trans_le len) = iota a.point ⊓ π.pull (b.atOrdinal i hi)

theorem extends_iff (a b : Condition κ «λ») :
    a.Extends b ↔ ∃ (π : Projection κ a.poset.Point b.poset.Point) (len : b.length ≤ a.length),
      (∀ d : π.dom, d.val ≤ a.point → π.map d ≤ b.point) ∧ ∀ (i : Ordinal.{u}) (hi : i < b.length),
        ∀ d : π.dom, d.val ≤ a.point → (d.val ∈ (a.atOrdinal i (hi.trans_le len)).val ↔
          π.map d ∈ (b.atOrdinal i hi).val) := by
  have cond (x : b.poset.Point) : x ∈ (iota b.point).val ↔ x ≤ b.point :=
    (iota_le_iff x _).symm.trans (iota_le_iota_iff b.separative _ _)
  constructor
  · rintro ⟨π,len,point,bits⟩
    refine ⟨π,len,fun d da => (cond _).1 (((iota_le_iff _ _).1 point : a.point ∈
      (π.pull (iota b.point)).val) d da),?_⟩
    intro i hi d da
    exact ((π.inf_eq_iff a.separative _ _ _).1 (bits i hi) d da).trans (π.mem_pull_dom d _)
  · rintro ⟨π,len,point,bits⟩
    refine ⟨π,len,(iota_le_iff _ _).2 (fun d da => (cond _).2 (point d da)),?_⟩
    intro i hi
    exact (π.inf_eq_iff a.separative _ _ _).2 fun d da => (bits i hi d da).trans (π.mem_pull_dom d _).symm

theorem extends_refl (a : Condition κ «λ») : a.Extends a :=
  (extends_iff _ _).2 ⟨Projection.id _ _,le_rfl,fun _ h => h,fun _ _ _ _ => Iff.rfl⟩

/-- Eskew–Hayut, Lemma 24. -/
theorem extends_trans (hu : ℵ₀ < κ) {a b c : Condition κ «λ»} (ab : a.Extends b) (bc : b.Extends c) :
    a.Extends c := by
  obtain ⟨π,lba,pba,sba⟩ := (extends_iff _ _).1 ab
  obtain ⟨ψ,lcb,pcb,scb⟩ := (extends_iff _ _).1 bc
  let σ := π.comp ψ hu a.complete
  let fst (d : σ.dom) : π.dom := ⟨d.val,d.prop.choose⟩
  let snd (d : σ.dom) : ψ.dom := ⟨π.map (fst d),d.prop.choose_spec⟩
  refine (extends_iff _ _).2 ⟨σ,lcb.trans lba,fun d da => pcb (snd d) (pba (fst d) da),?_⟩
  intro i hi d da
  exact (sba i (hi.trans_le lcb) (fst d) da).trans (scb i hi (snd d) (pba (fst d) da))

/-- The dual Shioya forcing W(κ,λ). -/
def forcingOrder (hu : ℵ₀ < κ) («λ» : Ordinal.{u}) : Preorder (Condition κ «λ») where
  le := Extends
  le_refl := extends_refl
  le_trans _ _ _ := extends_trans hu

end Condition
end
end Shioya
