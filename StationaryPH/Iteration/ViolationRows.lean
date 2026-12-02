import StationaryPH.Iteration.OrdinalEntries
import StationaryPH.Levy.GroundPower

namespace Threading.Material
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {K B : Type u} [LinearOrder K] [WellFoundedLT K] [AddCommGroup B] {M : Set ZFSet.{u}}
private abbrev o := ordinalValue (K := K)

private theorem finsets_mem (W : ZFCMinus M) (pw : Levy.HasPowerSet M) (hk : ZFSet.range (o (K := K)) ∈ M) :
    ZFSet.range (finCode (o (K := K))) ∈ M := by
  classical
  have mat := W.sep_mem W.transitive (finiteSetF (.inr ()) (.inl ())) (fun _ : Unit => ⟨_,W.infinity⟩)
    (pw _ hk) (fun s => s.toSet.Finite) (fun _ _ => realize_finiteSetF W _ _ _ rfl)
  convert mat using 1
  apply ZFSet.ext
  intro s
  rw [ZFSet.mem_range,ZFSet.mem_sep,Levy.mem_powerIn]
  constructor
  · rintro ⟨t,rfl⟩
    have elems : (finCode o t).toSet = o '' (t : Set K) := by ext y; exact mem_subsetCode
    refine ⟨⟨?_,W.finiteRange_mem (fun i : t => o i.1) (fun i => W.transitive hk (ZFSet.mem_range.2 ⟨i.1,rfl⟩))⟩,elems ▸ t.finite_toSet.image o⟩
    intro y hy
    obtain ⟨a,_,rfl⟩ := mem_subsetCode.1 hy
    exact ZFSet.mem_range.2 ⟨a,rfl⟩
  · rintro ⟨⟨hs,_⟩,hf⟩
    let t := (hf.preimage (f := o (K := K)) ordinalValue_injective.injOn).toFinset
    refine ⟨t,ZFSet.ext fun z => ?_⟩
    rw [finCode,mem_subsetCode]
    have iff' (i : K) : i ∈ t ↔ o i ∈ s := Set.Finite.mem_toFinset _
    exact ⟨fun ⟨i,hi,e⟩ => (show o i ∈ s from (iff' i).1 hi) |> fun h => e ▸ h,fun hz => by
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 (hs hz)
      exact ⟨i,(iff' i).2 hz,rfl⟩⟩

private abbrev Key (K : Type u) [LinearOrder K] := RowPair K × Finset K
private abbrev Value (K B : Type u) := K × (B × (B × B))

private def useTriple (t : Key K × Value K B) : Prop :=
  t.2.1 < t.1.1.1.1 ∧ t.2.1 ∉ t.1.2 ∧ t.2.2.2.2 ≠ t.2.2.2.1 - t.2.2.1

private def tripleSet (i : RowPair K) (x : K) (c : B ↪ ZFSet.{u}) (l r z : B) : ZFSet.{u} :=
  let e (a b : K) (d : B) := ZFSet.pair (ZFSet.pair (ZFSet.pair (o a) (o b)) (o x)) (c d)
  insert (e i.1.1 i.1.2 z) ({e i.1.1 i.1.1 l,e i.1.2 i.1.2 r} : ZFSet)

private def triples (c : B ↪ ZFSet.{u}) (t : Key K × Value K B) :=
  tripleSet t.1.1 t.2.1 c t.2.2.1 t.2.2.2.1 t.2.2.2.2

private theorem exceptions_eq (c : B ↪ ZFSet.{u}) (i : RowPair K) (s : Finset (Iio i.1.1)) (t : Finset K)
    (hs : ∀ x : Iio i.1.1, x ∈ s ↔ x.1 ∈ t) :
    (positionCode ordinalPosition c).exceptions i s =
      subsetCode (fun j => triples c ((i,t),j)) {j | useTriple ((i,t),j)} := by
  let v := positionCode (ordinalPosition (K := K)) c
  have triple (z : EntryCode.Violation i s B) : v.triple z = tripleSet i z.x.1 c z.first z.second z.value := by
    apply ZFSet.ext
    intro y
    rw [EntryCode.triple,ZFSet.mem_range,tripleSet,ZFSet.mem_insert_iff,ZFSet.mem_pair]
    constructor
    · rintro ⟨n,rfl⟩
      fin_cases n <;> simp [v,EntryCode.one,EntryCode.two,positionCode,splitEntry,ordinalPosition,twoCoord,rowPair,prodCode]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
  apply ZFSet.ext
  intro z
  rw [EntryCode.exceptions,ZFSet.mem_range,mem_subsetCode]
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨(m.x.1,m.first,m.second,m.value),⟨m.x.2,fun h => m.outside ((hs _).2 h),m.ne⟩,(triple m).symm⟩
  · rintro ⟨⟨x,l,r,b⟩,⟨hx,hxs,ne⟩,rfl⟩
    let m : EntryCode.Violation i s B := ⟨⟨x,hx⟩,fun H => hxs ((hs _).1 H),l,r,b,ne⟩
    exact ⟨m,triple m⟩

theorem violation_rows_mem (W : ZFCMinus M) (pw : Levy.HasPowerSet M) (hk : ZFSet.range (o (K := K)) ∈ M)
    (C : GroupIn M B) : (positionCode (ordinalPosition (K := K)) C.code).rows ∈ M := by
  classical
  let c := C.code
  let k := prodCode (rowPair (K := K)) (finCode (o (K := K)))
  let v := prodCode (o (K := K)) (prodCode c (prodCode c c))
  let p := prodCode k v
  have fin := finsets_mem W pw hk
  have kd : ZFSet.range k ∈ M := (range_prodCode _ _).symm ▸ W.prod_mem (rowPair_mem W hk) fin
  have vd : ZFSet.range v ∈ M := by simp only [v,range_prodCode]; exact W.prod_mem hk (W.prod_mem C.carrier (W.prod_mem C.carrier C.carrier))
  have pd : ZFSet.range p ∈ M := (range_prodCode _ _).symm ▸ W.prod_mem kd vd
  have ki : Function.Injective k := prodCode_injective rowPair_inj (finCode_injective ordinalValue_injective)
  have vi : Function.Injective v := prodCode_injective ordinalValue_injective (prodCode_injective c.injective (prodCode_injective c.injective c.injective))
  have pi := prodCode_injective ki vi
  let t := Term.input (W := M) (v := p)
  let a := t.first.first.first
  let b := t.first.first.second
  let x := t.second.first
  let l := t.second.second.first
  let r := t.second.second.second.first
  let y := t.second.second.second.second
  have small := W.separationReplacement.sep_mem pd x a
  have outside := subsetCode_compl_mem W.separationReplacement pi pd (W.separationReplacement.sep_mem pd x t.first.second)
  have bad := subsetCode_compl_mem W.separationReplacement pi pd
    (W.separationReplacement.sep_eq pd y ((Term.param C.sub).app (r.pair l)))
  have all := subsetCode_inter_mem W.separationReplacement pi small (subsetCode_inter_mem W.separationReplacement pi outside bad)
  have used : subsetCode p (useTriple : Key K × Value K B → Prop) ∈ M := by
    convert all using 1
    congr 1
    ext j
    simp only [p,k,v,prodCode,rowPair,firstCoord_pair,secondCoord_pair,mem_setOf_eq,mem_inter_iff,mem_compl_iff,
      ordinalValue_mem,finCode,val_mem_subsetCode ordinalValue_injective,valueAt_graph (prodCode_injective c.injective c.injective),
      c.injective.eq_iff,useTriple]
    change useTriple j ↔ _ ∧ _ ∧ ¬ c _ = valueAt (groupSub c) (ZFSet.pair _ _)
    rw [groupSub_value,c.injective.eq_iff]
    rfl
  have term : Term M p (triples c) := by
    let e := (((a.pair b).pair x).pair y).insert ((((a.pair a).pair x).pair l).upair (((b.pair b).pair x).pair r))
    simpa only [p,v,k,prodCode,rowPair,firstCoord_pair,secondCoord_pair,triples,tripleSet] using e
  let fam (i : Key K) := subsetCode (fun j => triples c (i,j)) {j | useTriple (i,j)}
  have famT : Term M k fam := Term.collect W.separationReplacement ki used term
  have rowsT := famT.collect_univ W.separationReplacement rowPair_inj (rowPair_mem W hk) fin
  have im := W.termImage_mem (rowPair_mem W hk) rowsT
  convert im using 1
  apply congrArg ZFSet.range
  funext i
  apply ZFSet.ext
  intro z
  rw [EntryCode.row,ZFSet.mem_range,ZFSet.mem_range]
  constructor
  · rintro ⟨s,e⟩
    let t := s.map (Function.Embedding.subtype (· ∈ Iio i.1.1))
    have eq := exceptions_eq c i s t (fun x => by
      refine ⟨fun hx => Finset.mem_map.2 ⟨x,hx,rfl⟩,?_⟩
      intro h
      obtain ⟨u,hu,e⟩ := Finset.mem_map.1 h
      exact (show u = x from Subtype.ext e) ▸ hu)
    exact ⟨t,eq.symm.trans e⟩
  · rintro ⟨t,e⟩
    let s := t.preimage (Subtype.val : Iio i.1.1 → K) Subtype.val_injective.injOn
    exact ⟨s,(exceptions_eq c i s t (fun x => by simp [s])).trans e⟩

end
end Threading.Material
