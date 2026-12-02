import StationaryPH.Forcing.InternalSequences

namespace Forcing.SetFormula
open Set Cardinal Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {κ : Cardinal.{u}} {P Q : Type u}
variable [Preorder P] [Preorder Q] {w : P → ZFSet.{u}} {v : Q → ZFSet.{u}}

/-- A projection from an internally closed forcing adds no short sequences of ground elements. -/
theorem PosetIn.sequence_mem_of_projection [OrderTop P] (p : PosetIn V w) (W : ZFCMinus V)
    (hw : Function.Injective w) {G : Set P} (gen : GenericOver V w G)
    (q : PosetIn V v) (hv : Function.Injective v) (cl : InternallyClosed V v κ)
    (π : Q → P) (mono : Monotone π) (onto : Function.Surjective π)
    (lift : ∀ s t, t ≤ π s → ∃ s' ≤ s, π s' ≤ t)
    (proj : graph v (w ∘ π) ∈ V) (hk : ZFSet.range (ordinalValue (K := κ.ord.toType)) ∈ V)
    (δ : Ordinal.{u}) (hd : δ < κ.ord) (f : δ.toType → ZFSet.{u}) (a : ZFSet.{u}) (ha : a ∈ V)
    (hf : ∀ i, f i ∈ a) (hg : graph ordinalValue f ∈ extension V w G) : graph ordinalValue f ∈ V := by
  let d := ordinalValue (K := δ.toType)
  have dom : ZFSet.range d ∈ V := by
    rw [show ZFSet.range d = _ from range_ordinalValue_principal (Ordinal.principalSegToType hd)]
    exact W.transitive hk (ZFSet.mem_range.2 ⟨_,rfl⟩)
  apply p.sequence_mem_of_intersections W hw gen dom _ f a ha hf hg
  intro R D hR op dense t
  let code := prodCode d v
  have rect : ZFSet.range code ∈ V := (range_prodCode d v).symm ▸ W.prod_mem dom q.carrier
  let i := Term.input (W := V) (v := code)
  have rel := W.separationReplacement.sep_mem rect (i.first.pair ((Term.param proj).app i.second)) (Term.param R.2)
  let S := {k : δ.toType × Q | π k.2 ∈ D k.1}
  have eqn : {k : δ.toType × Q | ZFSet.pair (firstCoord (code k))
      (valueAt (graph v (w ∘ π)) (secondCoord (code k))) ∈ R.1} = S := by
    ext k
    simp only [code,prodCode,firstCoord_pair,secondCoord_pair,valueAt_graph hv,Function.comp_apply,S,mem_setOf_eq]
    exact hR _ _
  have hS : subsetCode code S ∈ V := eqn ▸ rel
  have iff' (i : δ.toType) (s : Q) : ZFSet.pair (d i) (v s) ∈ subsetCode code S ↔ π s ∈ D i :=
    val_mem_subsetCode (prodCode_injective ordinalValue_injective hv) (a := (i,s))
  obtain ⟨s,rfl⟩ := onto t
  obtain ⟨s',hs,all⟩ := q.internallyDistributive W hv cl hd dom ⟨_,hS⟩ (fun i => π ⁻¹' D i) iff'
    (fun i _ _ h ht => op i (mono h) ht) (fun i a => by
      obtain ⟨b,hb,bd⟩ := dense i (π a)
      obtain ⟨a',h',hπ⟩ := lift a b hb
      exact ⟨a',h',op i hπ bd⟩) s
  exact ⟨π s',mono hs,all⟩

end
end Forcing.SetFormula
