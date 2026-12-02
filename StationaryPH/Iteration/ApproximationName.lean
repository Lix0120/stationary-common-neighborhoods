import StationaryPH.Iteration.PairedRepresentation
import StationaryPH.Iteration.OrdinalEntries

namespace Threading.Material
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {K A B : Type u} [LinearOrder K] [WellFoundedLT K] [AddCommGroup A] [AddCommGroup B]
variable {M : Set ZFSet.{u}}
private abbrev o := ordinalValue (K := K)
private abbrev w (c : A ↪ ZFSet.{u}) := Approx.code (entryCoding (K := K) c)

theorem heightSets_mem (c : A ↪ ZFSet.{u}) (W : ZFCMinus M) (hk : ZFSet.range (o (K := K)) ∈ M)
    (rc : ZFSet.range (w (K := K) c) ∈ M) : heightSets (w (K := K) c) ∈ M := by
  let v := prodCode (o (K := K)) (w (K := K) c)
  have hv : ZFSet.range v ∈ M := (range_prodCode _ _).symm ▸ W.prod_mem hk rc
  let t := Term.input (W := M) (v := v)
  let h := t.second.fiber (.param W.empty_mem)
  have yes := W.separationReplacement.sep_mem hv t.first (h.insert h)
  have test (a b : K) : o a ∈ insert (o b) (o b) ↔ a ≤ b := by
    rw [ZFSet.mem_insert_iff,ordinalValue_mem,ordinalValue_injective.eq_iff]
    exact ⟨fun e => e.elim Eq.le le_of_lt,fun z => z.lt_or_eq.symm⟩
  have rel : subsetCode v {k | k.1 ≤ k.2.height} ∈ M := by
    simpa only [v,w,prodCode,firstCoord_pair,secondCoord_pair,code_height,test] using yes
  have fam := Term.collect W.separationReplacement ordinalValue_injective rel t.second
  simpa only [v,prodCode,secondCoord_pair] using W.termImage_mem hk fam

theorem approximation_relation_mem (W : ZFCMinus M) (hk : ZFSet.range (o (K := K)) ∈ M)
    (c : A ↪ ZFSet.{u}) (d : B ↪ ZFSet.{u}) (dM : ZFSet.range d ∈ M)
    (rc : ZFSet.range (w (K := K) c) ∈ M) (π : A →+ B) (mapM : graph c (d ∘ π) ∈ M) :
    tagRelation (w c) (positionCode (ordinalPosition (K := K)) d).two (approximationTags π) ∈ M := by
  let e := (positionCode (ordinalPosition (K := K)) d).two
  let v := prodCode e (w (K := K) c)
  have hv : ZFSet.range v ∈ M := (range_prodCode _ _).symm ▸ W.prod_mem (twoEntries_mem W hk d dM) rc
  let t := Term.input (W := M) (v := v)
  let a := t.first.first.first.first
  let b := t.first.first.first.second
  let x := t.first.first.second
  let y := t.first.second
  let h := t.second.fiber (.param W.empty_mem)
  let read := (t.second.fiber (a.pair b)).app x
  have bound := W.separationReplacement.sep_mem hv b (h.insert h)
  have agrees := W.separationReplacement.sep_eq hv ((Term.param mapM).app read) y
  have inj : Function.Injective e := (positionCode (ordinalPosition (K := K)) d).injective.comp Sum.inr_injective
  have both := subsetCode_inter_mem W.separationReplacement (prodCode_injective inj (Approx.code_injective _)) bound agrees
  change subsetCode v (approximationTags π) ∈ M
  convert both using 1
  congr 1
  ext i
  have fe : e i.1 = ZFSet.pair (ZFSet.pair (ZFSet.pair (o i.1.a) (o i.1.b)) (o i.1.x.1)) (d i.1.value) := rfl
  simp only [v,prodCode,fe,firstCoord_pair,secondCoord_pair,w,code_height,ZFSet.mem_insert_iff,ordinalValue_mem,
    ordinalValue_injective.eq_iff,Set.mem_inter_iff,Set.mem_setOf_eq]
  change (∃ h : i.1.b ≤ i.2.height, π (i.2.rows _ _ _ _) = _) ↔
    (_ ∨ _) ∧ valueAt (graph c (d ∘ π)) (rowValue _ _ _ _) = _
  constructor
  · rintro ⟨hh,he⟩
    refine ⟨hh.lt_or_eq.symm,?_⟩
    rw [rowValue_code c i.2 ⟨_,i.1.lt.le.trans hh⟩ ⟨_,hh⟩ i.1.lt i.1.x,valueAt_graph c.injective]
    exact congrArg d he
  · rintro ⟨hh,he⟩
    have bnd := hh.elim Eq.le le_of_lt
    rw [rowValue_code c i.2 ⟨_,i.1.lt.le.trans bnd⟩ ⟨_,bnd⟩ i.1.lt i.1.x,valueAt_graph c.injective] at he
    exact ⟨bnd,d.injective he⟩

end
end Threading.Material
