import StationaryPH.Forcing.GroundUltrapower
import StationaryPH.Forcing.SequenceClosure

namespace Forcing.SetFormula.GroundUltrapower
open Set Cardinal FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {κ μ : Cardinal.{u}} {V : Set ZFSet.{u}} {m : ZFSet.{u}}

private theorem normalize_mem {W : Set ZFSet.{u}} (v : ZFCMinus W) {I K : Type u}
    (t : I → ZFSet.{u}) (ht : Function.Injective t) (a : I → ZFSet.{u}) (o : K → ZFSet.{u})
    (ho : ZFSet.range o ∈ W) (g : graph t a ∈ W) :
    graph t (fun i => graph o (fun j => valueAt (a i) (o j))) ∈ W := by
  let b (i : I) := ZFSet.pair (t i) (a i)
  let s := prodCode b o
  have h : ZFSet.range s ∈ W := range_prodCode b o ▸ v.prod_mem g ho
  let x := Term.input (W := W) (v := s)
  let R := ZFSet.range fun ij : I × K => ZFSet.pair (t ij.1) (ZFSet.pair (o ij.2) (valueAt (a ij.1) (o ij.2)))
  have hr : R ∈ W := by
    simpa only [s,b,prodCode,firstCoord_pair,secondCoord_pair] using
      v.termImage_mem h (x.first.first.pair (x.second.pair (x.first.second.app x.second)))
  have fibers (i : I) : sectionAt R (t i) = graph o (fun j => valueAt (a i) (o j)) := by
    apply ZFSet.ext; intro z; rw [mem_sectionAt,ZFSet.mem_range,graph,ZFSet.mem_range]
    constructor
    · rintro ⟨⟨k,j⟩,he⟩; obtain ⟨hk,hj⟩ := ZFSet.pair_inj.1 he; obtain rfl := ht hk; exact ⟨j,hj⟩
    · rintro ⟨j,rfl⟩; exact ⟨(i,j),rfl⟩
  let y := Term.input (W := W) (v := b)
  simpa only [b,firstCoord_pair,fibers,graph] using v.termImage_mem (show ZFSet.range b ∈ W from g) (y.first.pair (.fiber (.param hr) y.first))

variable (M : ZFCMinus m.toSet) (hk : kappaSet κ ∈ m.toSet) (U : NormalMUltrafilter m.toSet (vertex κ))

/-- The closure of the transitive ultrapower under the short sequences in V. -/
theorem closed_in_ground (v : ZFCMinus V) (hm : m ∈ V) (uV : UltrafilterIn V U) (wf : WellFounded U.rel)
    (ops : SeparationReplacement (target (normalUltrapower M hk U wf))) (cl : ClosedSequencesIn V m.toSet μ) (hkμ : μ ≤ κ) :
    ClosedSequencesIn V (target (normalUltrapower M hk U wf)) μ := by
  let N := normalUltrapower M hk U wf
  let σ (i : Shrink.{u} m.toSet) := rep M hk ((equivShrink m.toSet).symm i)
  let val := N.val ∘ σ
  let D := ZFSet.range val
  let H := graph (groundElement m) val
  have hH : H ∈ V := value_graph_mem M hk U v hm uV wf
  have hD : D ∈ V := by simpa only [H,D,graphRange_graph] using v.graphRange_mem hH
  have onto : Function.Surjective σ := (rep_surjective M hk).comp (equivShrink m.toSet).symm.surjective
  let φ : Fml (Unit ⊕ (Unit ⊕ Unit)) := hasEdge (.inr (.inr ())) (.inr (.inl ())) (.inl ())
  let args := fun _ : Unit => (⟨H,hH⟩ : V)
  have test (x y : V) : φ.Realize (relationEnv x y args) ↔ ZFSet.pair y.1 x.1 ∈ H := realize_hasEdge v.transitive _ _ _ _
  obtain ⟨pick,hpick,hval⟩ := v.uniformize φ args ⟨D,hD⟩ (fun x hx => by
    obtain ⟨i,hi⟩ := ZFSet.mem_range.1 hx
    exact ⟨⟨groundElement m i,v.transitive hm ((equivShrink m.toSet).symm i).2⟩,(test _ _).2 (pair_mem_graph.2 ⟨i,rfl,hi⟩)⟩)
  intro δ hd f hf hgraph
  have range (i) : f i ∈ D := by
    obtain ⟨a,ha⟩ := hf i
    obtain ⟨j,rfl⟩ := onto a
    exact ZFSet.mem_range.2 ⟨j,ha⟩
  let b (i) := (pick ⟨f i,range i⟩).1
  have pickVal (i) : ∃ j, groundElement m j = b i ∧ val j = f i := pair_mem_graph.1 ((test _ _).1 (hval ⟨f i,range i⟩))
  have bmem (i) : b i ∈ m := by
    obtain ⟨j,he,_⟩ := pickVal i; exact he ▸ ((equivShrink m.toSet).symm j).2
  let a (i) := rep M hk (⟨b i,bmem i⟩ : m.toSet)
  have ha (i) : N.val (a i) = f i := by
    obtain ⟨j,he,hv⟩ := pickVal i
    have eq : (equivShrink m.toSet).symm j = ⟨b i,bmem i⟩ := Subtype.ext he
    exact (congrArg (fun y => N.val (rep M hk y)) eq).symm.trans hv
  have hb : graph ordinalValue b ∈ V := by
    let I (i : δ.toType) := ZFSet.pair (ordinalValue i) (f i)
    let z := Term.input (W := V) (v := I)
    have im := v.termImage_mem (show ZFSet.range I ∈ V from hgraph) (z.first.pair (.app (.param hpick) z.second))
    have ev (i) : valueAt (graph Subtype.val (fun x => (pick x).1)) (f i) = b i :=
      valueAt_graph (v := fun x : D.toSet => x.1) (f := fun x : D.toSet => (pick x).1) Subtype.val_injective ⟨f i,range i⟩
    change ZFSet.range (fun i => ZFSet.pair (firstCoord (I i)) (valueAt (graph Subtype.val (fun x => (pick x).1)) (secondCoord (I i)))) ∈ V at im
    simpa only [I,firstCoord_pair,secondCoord_pair,ev] using im
  have dom : ZFSet.range (vertex κ) ∈ m.toSet := (range_eq_subsetCode _).symm ▸ hk
  apply graph_mem_ultrapower_of_representatives M dom N ops hkμ hd f a ha
  exact normalize_mem M ordinalValue ordinalValue_injective b (vertex κ) dom (cl δ hd b bmem hb)

end
end Forcing.SetFormula.GroundUltrapower
