import StationaryPH.Levy.SmallPreservationLimit

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {κ Λ : Cardinal.{u}} {x y : ZFSet.{u}}

/-- Every set in the transitive closure of {x} has size less than Λ. -/
abbrev HereditarilyLT (Λ : Cardinal.{u}) (x : ZFSet.{u}) := x.Hereditarily (fun a => size a < Λ)

theorem HereditarilyLT.of_hereditary (hlt : κ < Λ) (h : Hereditary V (vertex κ) x) : HereditarilyLT Λ x := by
  induction x using ZFSet.inductionOn with | h x ih =>
    exact ZFSet.hereditarily_iff.2 ⟨(size_le_of_hereditary h).trans_lt hlt,fun z hz => ih z hz (hereditarySets_transitive h hz)⟩

theorem HereditarilyLT.internal (h : HereditarilyLT Λ x) (v : ZFCMinus V) (hu : ℵ₀ ≤ Λ)
    (hd : ordinalSet Λ ∈ V) (hx : x ∈ V) : Hereditary V (vertex Λ) x := by
  induction x using ZFSet.inductionOn with | h x ih =>
    exact hereditary_of_small v hu hd hx h.self (fun z hz => ih z hz (h.mem hz) (v.transitive hx hz))

theorem HereditarilyLT.subset (h : HereditarilyLT Λ x) (hs : y ⊆ x) : HereditarilyLT Λ y :=
  ZFSet.hereditarily_iff.2 ⟨(size_mono hs).trans_lt h.self,fun _ hz => h.mem (hs hz)⟩

theorem HereditarilyLT.upair (hx : HereditarilyLT Λ x) (hy : HereditarilyLT Λ y) (hu : ℵ₀ ≤ Λ) :
    HereditarilyLT Λ ({x,y} : ZFSet) := by
  let f : ULift.{u} Bool → ZFSet.{u} := fun i => if i.down then x else y
  have eq : ({x,y} : ZFSet) = ZFSet.range f := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_pair,ZFSet.mem_range]
    refine ⟨fun h => h.elim (fun e => ⟨⟨true⟩,e.symm⟩) (fun e => ⟨⟨false⟩,e.symm⟩),?_⟩
    rintro ⟨⟨i⟩,rfl⟩; cases i <;> simp [f]
  apply ZFSet.hereditarily_iff.2
  refine ⟨eq.symm ▸ (card_range_le f).trans_lt ?_,fun z hz => ?_⟩
  · simpa using (nat_lt_aleph0 2).trans_le hu
  · rcases ZFSet.mem_pair.1 hz with rfl | rfl <;> assumption

theorem HereditarilyLT.orderPair (hx : HereditarilyLT Λ x) (hy : HereditarilyLT Λ y) (hu : ℵ₀ ≤ Λ) :
    HereditarilyLT Λ (ZFSet.pair x y) := by
  rw [ZFSet.pair,← ZFSet.pair_eq_singleton x]
  exact (hx.upair hx hu).upair (hx.upair hy hu) hu

theorem HereditarilyLT.product (hx : HereditarilyLT Λ x) (hy : HereditarilyLT Λ y) (hu : ℵ₀ ≤ Λ) :
    HereditarilyLT Λ (ZFSet.prod x y) := by
  refine ZFSet.hereditarily_iff.2 ⟨(size_product_le _ _).trans_lt (mul_lt_of_lt hu hx.self hy.self),?_⟩
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := ZFSet.mem_prod.1 hz
  exact HereditarilyLT.orderPair (hx.mem ha) (hy.mem hb) hu

theorem HereditarilyLT.order {P : Type u} [Preorder P] {w : P → ZFSet.{u}}
    (h : HereditarilyLT Λ (ZFSet.range w)) (hu : ℵ₀ ≤ Λ) : HereditarilyLT Λ (orderCode w) := by
  apply (h.product h hu).subset
  intro z hz
  obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_subsetCode.1 hz
  exact ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_range.2 ⟨a,rfl⟩,ZFSet.mem_range.2 ⟨b,rfl⟩⟩

end
end Levy
