import StationaryPH.Iteration.RowValues
import StationaryPH.Threading.Names.AllCoefficients
import StationaryPH.Forcing.IndexedFamilies

namespace Threading.Material
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {K A : Type u} [LinearOrder K] [WellFoundedLT K] {M : Set ZFSet.{u}}
private abbrev o := ordinalValue (K := K)

def rowPair (i : RowPair K) := ZFSet.pair (o i.1.1) (o i.1.2)
def oneCoord (i : OneCoord K) := ZFSet.pair (o i.1) (o i.2.1)
def twoCoord (i : TwoCoord K) := ZFSet.pair (rowPair i.1) (o i.2.1)

theorem rowPair_inj : Function.Injective (rowPair (K := K)) :=
  (prodCode_injective ordinalValue_injective ordinalValue_injective).comp Subtype.val_injective

theorem oneCoord_inj : Function.Injective (oneCoord (K := K)) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  obtain rfl := ordinalValue_injective (ZFSet.pair_inj.1 h).1
  obtain rfl : x = y := Subtype.ext (ordinalValue_injective (ZFSet.pair_inj.1 h).2)
  rfl

theorem twoCoord_inj : Function.Injective (twoCoord (K := K)) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  obtain rfl := rowPair_inj (ZFSet.pair_inj.1 h).1
  obtain rfl : x = y := Subtype.ext (ordinalValue_injective (ZFSet.pair_inj.1 h).2)
  rfl

def ordinalPosition : Position K ↪ ZFSet.{u} where
  toFun := Sum.elim (fun i => ZFSet.pair (ZFSet.pair (o i.1) (o i.1)) (o i.2.1)) twoCoord
  inj' := by
    rintro (⟨a,x⟩|⟨⟨⟨a,b⟩,ab⟩,x⟩) (⟨e,y⟩|⟨⟨⟨e,f⟩,ef⟩,y⟩) h
    · obtain rfl := ordinalValue_injective (ZFSet.pair_inj.1 (ZFSet.pair_inj.1 h).1).1
      obtain rfl : x = y := Subtype.ext (ordinalValue_injective (ZFSet.pair_inj.1 h).2)
      rfl
    · obtain ⟨e₁,e₂⟩ := ZFSet.pair_inj.1 (ZFSet.pair_inj.1 h).1
      exact (ef.ne (ordinalValue_injective (e₁.symm.trans e₂))).elim
    · obtain ⟨e₁,e₂⟩ := ZFSet.pair_inj.1 (ZFSet.pair_inj.1 h).1
      exact (ab.ne (ordinalValue_injective (e₁.trans e₂.symm))).elim
    · exact congrArg Sum.inr (twoCoord_inj h)

theorem rowPair_mem (W : ZFCMinus M) (hk : ZFSet.range (o (K := K)) ∈ M) : ZFSet.range (rowPair (K := K)) ∈ M := by
  let v := prodCode (o (K := K)) (o (K := K))
  have d : ZFSet.range v ∈ M := (range_prodCode _ _).symm ▸ W.prod_mem hk hk
  have t := Term.input (W := M) (v := v)
  simpa only [v,prodCode,firstCoord_pair,secondCoord_pair,ordinalValue_mem] using W.separationReplacement.sep_mem d t.first t.second

theorem oneCoord_mem (W : ZFCMinus M) (hk : ZFSet.range (o (K := K)) ∈ M) : ZFSet.range (oneCoord (K := K)) ∈ M := by
  let d := rowPair (K := K)
  have im := W.termImage_mem (rowPair_mem W hk) ((Term.input (W := M) (v := d)).second.pair Term.input.first)
  convert im using 1
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_range,ZFSet.mem_range]
  exact ⟨fun ⟨⟨a,x⟩,e⟩ => ⟨⟨(x.1,a),x.2⟩,by simpa only [d,rowPair,oneCoord,firstCoord_pair,secondCoord_pair] using e⟩,
    fun ⟨⟨⟨x,a⟩,h⟩,e⟩ => ⟨⟨a,⟨x,h⟩⟩,by simpa only [d,rowPair,oneCoord,firstCoord_pair,secondCoord_pair] using e⟩⟩

theorem twoCoord_mem (W : ZFCMinus M) (hk : ZFSet.range (o (K := K)) ∈ M) : ZFSet.range (twoCoord (K := K)) ∈ M := by
  let v := prodCode (rowPair (K := K)) (o (K := K))
  have d : ZFSet.range v ∈ M := (range_prodCode _ _).symm ▸ W.prod_mem (rowPair_mem W hk) hk
  let t := Term.input (W := M) (v := v)
  have h := W.separationReplacement.sep_mem d t.second t.first.first
  convert h using 1
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_range,mem_subsetCode]
  simp only [v,prodCode,rowPair,firstCoord_pair,secondCoord_pair,ordinalValue_mem,mem_setOf_eq]
  exact ⟨fun ⟨⟨i,x⟩,e⟩ => ⟨(i,x.1),x.2,e⟩,fun ⟨⟨i,x⟩,h,e⟩ => ⟨⟨i,⟨x,h⟩⟩,e⟩⟩

private theorem range_reindex {I J : Type u} (e : I ≃ J) (f : J → ZFSet.{u}) :
    ZFSet.range (f ∘ e) = ZFSet.range f := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_range,ZFSet.mem_range]
  exact ⟨fun ⟨i,h⟩ => ⟨e i,h⟩,fun ⟨j,h⟩ => ⟨e.symm j,by simpa using h⟩⟩

theorem twoEntries_mem (W : ZFCMinus M) (hk : ZFSet.range (o (K := K)) ∈ M)
    (c : A ↪ ZFSet.{u}) (d : ZFSet.range c ∈ M) :
    ZFSet.range (positionCode (ordinalPosition (K := K)) c).two ∈ M := by
  let e : TwoEntry K A ≃ TwoCoord K × A :=
    ⟨fun i => (⟨⟨(i.a,i.b),i.lt⟩,i.x⟩,i.value),fun ⟨⟨⟨⟨a,b⟩,ab⟩,x⟩,y⟩ => ⟨a,b,ab,x,y⟩,fun _ => rfl,fun _ => rfl⟩
  change ZFSet.range (prodCode twoCoord c ∘ e) ∈ M
  rw [range_reindex,range_prodCode]
  exact W.prod_mem (twoCoord_mem W hk) d

theorem position_coordinates_mem (W : ZFCMinus M) (hk : ZFSet.range (o (K := K)) ∈ M)
    (c : A ↪ ZFSet.{u}) (d : ZFSet.range c ∈ M) :
    (positionCode (ordinalPosition (K := K)) c).coordinates ∈ M := by
  let v := prodCode (oneCoord (K := K)) c
  let t := Term.input (W := M) (v := v)
  let q := ((t.first.first.pair t.first.first).pair t.first.second).pair t.second
  have fam := q.collect_univ W.separationReplacement oneCoord_inj (oneCoord_mem W hk) d
  simpa only [v,prodCode,oneCoord,firstCoord_pair,secondCoord_pair] using W.termImage_mem (oneCoord_mem W hk) fam

end
end Threading.Material
