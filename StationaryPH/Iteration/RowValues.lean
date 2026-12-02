import StationaryPH.Iteration.PairedGeneric

namespace Threading.Material
open Set Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {K A : Type u} [LinearOrder K] [WellFoundedLT K] [AddCommGroup A]
private abbrev o := ordinalValue (K := K)

def rowValue (s a b x : ZFSet.{u}) := valueAt (sectionAt s (ZFSet.pair a b)) x

private theorem rowValue_unique {s a b x z : ZFSet.{u}} (hz : ∀ y, tag a b x y ∈ s ↔ y = z) :
    rowValue s a b x = z := by
  have eq : sectionAt (sectionAt s (ZFSet.pair a b)) x = {z} := by
    apply ZFSet.ext
    intro y
    simpa only [mem_sectionAt,ZFSet.mem_singleton] using hz y
  exact (congrArg ZFSet.sUnion eq).trans ZFSet.sUnion_singleton

theorem rowValue_code (c : A ↪ ZFSet.{u}) (p : Approx K A) (a b : Iic p.height)
    (ab : a.1 < b.1) (x : Iio a.1) :
    rowValue (p.code (entryCoding c)) (o a.1) (o b.1) (o x.1) = c (p.rows a b ab x) := by
  apply rowValue_unique
  intro y
  refine ⟨fun h => ?_,fun e => e ▸ (reads_code c p a b ab x _).2 rfl⟩
  have hy : y ∈ ZFSet.range c := by
    obtain ⟨i,_,e⟩ := mem_subsetCode.1 h
    cases i with
    | inl i =>
      change ZFSet.pair ∅ (o i) = ZFSet.pair (ZFSet.pair _ _) (ZFSet.pair _ _) at e
      have impossible : (∅ : ZFSet.{u}) = ZFSet.pair (o a.1) (o b.1) := (ZFSet.pair_inj.1 e).1
      have mem : ({o a.1} : ZFSet) ∈ ZFSet.pair (o a.1) (o b.1) := ZFSet.mem_pair.2 (Or.inl rfl)
      rw [← impossible] at mem
      exact (ZFSet.not_mem_empty _ mem).elim
    | inr t => exact ZFSet.mem_range.2 ⟨t.value,(ZFSet.pair_inj.1 (ZFSet.pair_inj.1 e).2).2⟩
  obtain ⟨z,rfl⟩ := ZFSet.mem_range.1 hy
  exact congrArg c ((reads_code c p a b ab x z).1 h).symm

theorem rowValue_thread (c : A ↪ ZFSet.{u}) {η : K} (ψ : One (Iic η) A) (a : Iic η) (x : Iio a.1) :
    rowValue (threadRows c ψ) (o a.1) (ZFSet.range (o (K := K))) (o x.1) = c (-ψ a x) := by
  apply rowValue_unique
  intro y
  refine ⟨fun h => ?_,fun e => e ▸ (row_mem c ψ a x _).2 rfl⟩
  obtain ⟨⟨i,j⟩,eq⟩ := ZFSet.mem_range.1 h
  obtain rfl : i = a := Subtype.ext (ordinalValue_injective (ZFSet.pair_inj.1 (ZFSet.pair_inj.1 eq).1).1)
  obtain rfl : j = x := Subtype.ext (ordinalValue_injective (ZFSet.pair_inj.1 (ZFSet.pair_inj.1 eq).2).1)
  exact (ZFSet.pair_inj.1 (ZFSet.pair_inj.1 eq).2).2.symm

theorem groupSub_value (c : A ↪ ZFSet.{u}) (x y : A) :
    valueAt (groupSub c) (ZFSet.pair (c x) (c y)) = c (x-y) :=
  valueAt_graph (v := prodCode c c) (prodCode_injective c.injective c.injective) (x,y)

end
end Threading.Material
