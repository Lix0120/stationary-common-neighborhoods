import StationaryPH.Iteration.NodeEnumeration
import StationaryPH.Iteration.DenseIsoFormula
import StationaryPH.Levy.Stationary

namespace Collapse
open Set Cardinal FirstOrder Threading Threading.Material Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {μ κ : Cardinal.{u}} {A : Type u} [AddCommGroup A] (c : A ↪ ZFSet.{u})
variable {M V : Set ZFSet.{u}} (hm : μ.IsRegular) (hr : κ.IsRegular) (le : μ ≤ κ)
variable (hu : ℵ₀ < κ) (hp : κ ^< κ ≤ κ) (hA : #A ≤ κ)
private abbrev Part (μ κ : Cardinal.{u}) := Levy.Embedding.Fn μ κ
private abbrev pc := pairedCode (K := κ.ord.toType) c
private abbrev vc := Levy.Embedding.coordinateCode (ν := μ) (κ := κ)

include hm hr le hu hp hA
/-- Equation (7.1) inside the model. Each fiber is labeled in the κ-order
of the nodes, using the transitive collapse of the order on the fibers. -/
theorem denseIso_mem (W : ZFCMinus M) (hμ : Levy.ordinalSet μ ∈ M) (hκ : Levy.ordinalSet κ ∈ M)
    (pairs : ZFSet.range (pc (κ := κ) c) ∈ M) (funcs : ZFSet.range (vc (μ := μ) (κ := κ)) ∈ M)
    (prod : PosetIn M (prodCode (pc (κ := κ) c) (vc (μ := μ) (κ := κ))))
    (small : ZFSet.range (prodCode (pc (κ := κ) c) (vc (μ := μ) (κ := κ))) ∈ hereditarySets M κ.ord.toType) :
    ∃ (D : Set (Paired κ.ord.toType A × Part μ κ)) (F : Set (Part μ κ)) (e : D ≃o F),
      (∀ p, ∃ q ∈ D, q ≤ p) ∧ (∀ p, ∃ q ∈ F, q ≤ p) ∧ DenseIso.code (prodCode (pc c) vc) vc e ∈ M := by
  let T := tree (A := A) hm hr le
  let w := nodeCode c hm hr le
  have nodes := nodeCode_range_mem c hm hr le W hμ hκ pairs funcs
  have hsmall := hereditary_of_subset W small nodes (show ZFSet.range w ⊆ ZFSet.range (prodCode (pc (κ := κ) c) (vc (μ := μ) (κ := κ))) from by
    intro z hz; obtain ⟨p,rfl⟩ := ZFSet.mem_range.1 hz; exact ZFSet.mem_range.2 ⟨toProduct hm hr le p,rfl⟩)
  obtain ⟨idx,hidx⟩ := rank_graph_of_hereditary W w hsmall
  have card (a) (H : T.History a) : #(T.Fiber H) = κ := (levels_fiberCard (hμ := hm.1) (hκ := hr) (hm := le) hu hp hA a H).trans (mk_ord_toType κ)
  let e₀ := toProduct (A := A) hm hr le
  let e₁ := Sequence.toCondition (K := κ.ord.toType) hm.1
  let f := Tree.ordinalIso idx card
  let e := (OrderEmbedding.orderIso (f := e₀)).symm.trans (f.trans (OrderEmbedding.orderIso (f := e₁)))
  have he := Tree.ordinalIso_graph_mem idx card hm.1 w W hκ nodes (node_order_mem c hm hr le W nodes prod.order) hidx
    (node_level_mem c hm hr le W nodes hμ hκ)
  have eq : DenseIso.code (prodCode (pc c) vc) vc e = graph w (vc ∘ e₁ ∘ f) := by
    apply ZFSet.ext; intro z; rw [DenseIso.code,graph,graph,ZFSet.mem_range,ZFSet.mem_range]
    have step (p : Position T) :
      ZFSet.pair ((prodCode (pc c) vc) ((OrderEmbedding.orderIso (f := e₀)) p).1) (vc (e ((OrderEmbedding.orderIso (f := e₀)) p)).1) =
        ZFSet.pair (w p) (vc (e₁ (f p))) := by
      change ZFSet.pair (w p) (vc (e₁ (f ((OrderEmbedding.orderIso (f := e₀)).symm ((OrderEmbedding.orderIso (f := e₀)) p))))) = _
      rw [OrderIso.symm_apply_apply]
    constructor
    · rintro ⟨i,hi⟩; obtain ⟨p,rfl⟩ := (OrderEmbedding.orderIso (f := e₀)).surjective i; exact ⟨p,(step p).symm.trans hi⟩
    · rintro ⟨p,hp⟩; exact ⟨(OrderEmbedding.orderIso (f := e₀)) p,(step p).trans hp⟩
  letI : Nonempty κ.ord.toType := mk_ne_zero_iff.mp ((aleph0_pos.trans hu).trans_eq (mk_ord_toType _).symm).ne'
  refine ⟨range e₀,range e₁,e,fun p => ?_,fun q => ?_,eq.symm ▸ he⟩
  · obtain ⟨t,hl⟩ := toProduct_dense hm hr le p; exact ⟨_,⟨t,rfl⟩,hl⟩
  · obtain ⟨s,hs⟩ := Sequence.dense hm q; exact ⟨_,⟨s,rfl⟩,hs⟩

/-- The dense isomorphism is in M[G] when D × C is in the elementary weak model. -/
theorem denseIso_mem_of_elementary (W : ZFCMinus M) (V₀ : ZFCMinus V)
    (inc : M ↪ₑ[setLanguage] hereditarySets V κ.ord.toType) (hi : ∀ x, (inc x).1 = x.1)
    (hμ : Levy.ordinalSet μ ∈ M) (hκ : Levy.ordinalSet κ ∈ M) (hV : Levy.ordinalSet κ ∈ V)
    (pairs : ZFSet.range (pc (κ := κ) c) ∈ M) (funcs : ZFSet.range (vc (μ := μ) (κ := κ)) ∈ M)
    (prod : PosetIn M (prodCode (pc (κ := κ) c) (vc (μ := μ) (κ := κ)))) :
    ∃ (D : Set (Paired κ.ord.toType A × Part μ κ)) (F : Set (Part μ κ)) (e : D ≃o F),
      (∀ p, ∃ q ∈ D, q ≤ p) ∧ (∀ p, ∃ q ∈ F, q ≤ p) ∧ DenseIso.code (prodCode (pc c) vc) vc e ∈ M :=
  denseIso_mem c hm hr le hu hp hA W hμ hκ pairs funcs prod (Levy.hereditary_of_elementary V₀ W hu.le hV hκ inc hi ⟨_,prod.carrier⟩)

end
end Collapse
