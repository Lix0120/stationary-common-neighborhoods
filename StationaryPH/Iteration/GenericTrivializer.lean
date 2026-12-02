import StationaryPH.Iteration.OrdinalEntries
import StationaryPH.Iteration.ThreadGeneric

namespace Threading.Material
open Set Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {K A : Type u} [LinearOrder K] [WellFoundedLT K] [OrderBot K] [NoMaxOrder K] [AddCommGroup A]
variable {M : Set ZFSet.{u}} (c : A ↪ ZFSet.{u}) {r : Set (Approx K A)}
variable (high : ∀ a, ∃ p ∈ r, a ≤ p.height) (gd : DirectedOn (· ≥ ·) r) (gu : IsUpperSet r)

/-- The union of the generic threads gives a trivializer coded in the threading extension. -/
theorem generic_trivializer (W : ZFCMinus M) (hk : ZFSet.range (ordinalValue (K := K)) ∈ M)
    (zero : c 0 ∈ M) (sub : groupSub c ∈ M) (tp : PosetIn M (threadCode c high gd gu))
    {T : Set (Thread (genericTwo r high))} (gen : GenericOver M (threadCode c high gd gu) T) :
    ∃ ψ : One (univ : Set K) A, Trivializes (genericTwo r high) ψ ∧
      subsetCode (positionCode ordinalPosition c).one (oneGraph ψ) ∈ extension M (threadCode c high gd gu) T := by
  let v := threadCode c high gd gu
  let V := extension M v T
  have Z := tp.extension_zfc W (threadCode_injective c high gd gu) gen
  have incl : M ⊆ V := ground_subset_extension W (tp.conditions ⊤) (gen.top_mem tp)
  have th := thread_heights c high gd gu W hk tp gen
  obtain ⟨ψ,trivializes,agrees⟩ := thread_union th gen.dir
  refine ⟨ψ,trivializes,?_⟩
  have ht := gen.code_mem_extension W tp
  have paired := (pairedFilter_code c high gd gu T).symm ▸ ht
  have rows := (reconstruct c high gd gu Z gen.up th paired).2
  let o := ordinalValue (K := K)
  let entry (i : OneCoord K) := tag (o i.1) (ZFSet.range o) (o i.2.1) (c (-ψ ⟨i.1,trivial⟩ i.2))
  have eq : ZFSet.sUnion (subsetCode (fun t : Thread (genericTwo r high) => threadRows c t.rows) T) = ZFSet.range entry := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_sUnion,ZFSet.mem_range]
    constructor
    · rintro ⟨s,hs,hz⟩
      obtain ⟨t,ht,rfl⟩ := mem_subsetCode.1 hs
      obtain ⟨⟨a,x⟩,e⟩ := ZFSet.mem_range.1 hz
      have q := congrFun (congrFun (agrees t ht) a) x
      exact ⟨⟨a.1,x⟩,(congrArg (fun y => tag (o a.1) (ZFSet.range o) (o x.1) (c (-y))) q).trans e⟩
    · rintro ⟨⟨a,x⟩,rfl⟩
      obtain ⟨t,ht,ha⟩ := th a
      let i : Iic t.height := ⟨a,ha⟩
      have q := congrFun (congrFun (agrees t ht) i) x
      refine ⟨_,mem_subsetCode.2 ⟨t,ht,rfl⟩,ZFSet.mem_range.2 ⟨⟨i,x⟩,?_⟩⟩
      exact congrArg (fun y => tag (o a) (ZFSet.range o) (o x.1) (c (-y))) q.symm
  have src : ZFSet.range entry ∈ V := eq ▸ Z.union_mem rows
  let t := Term.input (W := V) (v := entry)
  have out := Z.termImage_mem src ((((t.first.first.pair t.first.first).pair t.second.first).pair
    ((Term.param (incl sub)).app ((Term.param (incl zero)).pair t.second.second))))
  rw [graphOne_eq]
  convert out using 1
  apply congrArg ZFSet.range
  funext i
  simp [entry,graph,ordinalPosition,tag,firstCoord_pair,secondCoord_pair,groupSub_value,o]

end
end Threading.Material
