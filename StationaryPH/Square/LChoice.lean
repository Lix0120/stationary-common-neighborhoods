import StationaryPH.Square.InitialSegments
import StationaryPH.Square.GodelHierarchy
import StationaryPH.Square.LModel
import StationaryPH.Forcing.ModelCollapse

namespace Square.Constructible
open Set Function Forcing Forcing.SetFormula Extraction.InternalSets
open Jensen (Term)
open scoped Ordinal
universe u
noncomputable section

private def flipTerm : Term (Fin 1) := (Term.var 0).image
  ((Jensen.RudHistory.field true Term.bound).orderedPair (Jensen.RudHistory.field false Term.bound))

private theorem flip_graph {I : Type u} (f k : I → ZFSet.{u}) :
    flipTerm.eval ![graph f k] = graph k f := by
  apply ZFSet.ext; intro p
  simp only [flipTerm,Term.eval_image,ZFSet.mem_range,graph,ZFSet.mem_range,Term.eval_orderedPair,Jensen.RudHistory.eval_field]
  constructor
  · rintro ⟨z,e⟩
    obtain ⟨i,ei⟩ := ZFSet.mem_range.1 z.2
    refine ⟨i,?_⟩
    change ZFSet.pair (k i) (f i) = p
    change ZFSet.pair (Jensen.Auxiliary.part true z.1) (Jensen.Auxiliary.part false z.1) = p at e
    simpa only [← ei,Jensen.Auxiliary.part_pair,Bool.false_eq_true,if_false,if_true] using e
  · rintro ⟨i,rfl⟩
    refine ⟨⟨ZFSet.pair (f i) (k i),ZFSet.mem_range.2 ⟨i,rfl⟩⟩,?_⟩
    change ZFSet.pair (Jensen.Auxiliary.part true (ZFSet.pair (f i) (k i)))
      (Jensen.Auxiliary.part false (ZFSet.pair (f i) (k i))) = ZFSet.pair (k i) (f i)
    simp [Jensen.Auxiliary.part_pair]

private theorem flip_graph_mem {I : Type u} (f k : I → ZFSet.{u}) (h : graph f k ∈ universeL) :
    graph k f ∈ universeL := by
  rw [← Jensen.universeJ_eq_universeL] at h ⊢
  obtain ⟨α,ha⟩ := h
  exact ⟨α,flip_graph f k ▸ Jensen.Closed.term (Jensen.level_closed α) flipTerm ![graph f k]
    (fun i => by fin_cases i; exact ha)⟩

/-- Every constructible set has a constructible ordinal enumeration. -/
theorem wellOrder (a : universeL.{u}) : ∃ o : universeL.{u}, o.1.IsOrdinal ∧
    ∃ e : o.1.toSet ≃ a.1.toSet, graph (fun x : o.1.toSet => x.1) (fun x => (e x).1) ∈ universeL := by
  obtain ⟨α,ha⟩ : ∃ α, a.1 ∈ Jensen.level α := by
    obtain ⟨α,h⟩ := a.2
    exact ⟨α,(Jensen.godel_level_mem α).1 h⟩
  let I := Shrink.{u} a.1.toSet
  let e : I ≃ a.1.toSet := (equivShrink a.1.toSet).symm
  let f (i : I) := (e i).1
  have hf : Injective f := Subtype.val_injective.comp e.injective
  let r (i j : I) := Jensen.CanonicalOrder.before (f i) (f j)
  let t (i : I) : (Jensen.level α).toSet := ⟨f i,Jensen.level_transitive _ _ ha (e i).2⟩
  let R := fun x y : (Jensen.level α).toSet => Jensen.CanonicalOrder.before x.1 y.1
  letI : IsWellOrder _ R := Jensen.CanonicalOrder.wellOrder α
  let j : r ↪r R := ⟨⟨t,fun _ _ h => hf (congrArg (fun j : (Jensen.level α).toSet => j.1) h)⟩,Iff.rfl⟩
  letI : IsWellOrder I r := j.isWellOrder
  let k (i : I) := ordinal (Ordinal.typein r i)
  have hk : Injective k := by
    intro i j e
    apply Ordinal.typein_injective r
    simpa only [k,rank_ordinal] using congrArg ZFSet.rank e
  have hcol : ∀ i, collapse r (IsWellFounded.wf (r := r)) i = k i := by
    apply collapse_eq
    · intro i j
      rw [← Ordinal.typein_lt_typein r]
      exact (show ordinal (Ordinal.typein r i) ∈ ordinal (Ordinal.typein r j) ↔ Ordinal.typein r i < Ordinal.typein r j from
        by rw [mem_ordinal]; exact ⟨fun ⟨b,lt,e⟩ => (show b = Ordinal.typein r i by simpa only [rank_ordinal] using congrArg ZFSet.rank e) ▸ lt, fun h => ⟨_,h,rfl⟩⟩).symm
    · intro i z hz
      obtain ⟨b,hb,e⟩ := mem_ordinal.1 hz
      obtain ⟨j,hj⟩ := Ordinal.typein_surj r (hb.trans (Ordinal.typein_lt_type r i))
      exact ⟨j,(congrArg ordinal hj).trans e⟩
  have d : ZFSet.range f = a.1 := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_range]
    exact ⟨fun ⟨i,h⟩ => h ▸ (e i).2,fun h => ⟨e.symm ⟨z,h⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
  let o := ordinal (Ordinal.type r)
  let g := Jensen.Auxiliary.order (ω*α)
  have wg : g ∈ universeL := by
    rw [← Jensen.universeJ_eq_universeL]
    exact ⟨Order.succ α,Jensen.Auxiliary.order_mem ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono (Order.lt_succ α))⟩
  have fg : graph f k ∈ universeL := by
    rw [← funext hcol]
    apply zfMinus.collapse_graph_mem f (d.symm ▸ a.2) _ ⟨g,wg⟩
    intro i j
    apply Iff.symm
    exact Jensen.CanonicalOrder.before_iff ((Jensen.aux_omega_mul α).symm ▸ (t j).2)
  have kg := flip_graph_mem _ _ fg
  apply zfMinus.wellOrder_of_cover a ⟨o,ordinal_mem_universeL _⟩ ⟨graph k f,kg⟩ (ordinal_isOrdinal _)
  · intro i x y hx hy
    obtain ⟨n,hn,hx⟩ := pair_mem_graph.1 hx
    obtain ⟨m,hm,hy⟩ := pair_mem_graph.1 hy
    exact hx.symm.trans ((congrArg f (hk (hn.trans hm.symm))).trans hy)
  · intro x hx
    let i := e.symm ⟨x,hx⟩
    exact ⟨k i,mem_ordinal.2 ⟨_,Ordinal.typein_lt_type r i,rfl⟩,
      pair_mem_graph.2 ⟨i,rfl,congrArg Subtype.val (e.apply_symm_apply _)⟩⟩

/-- L satisfies ZFC without Power Set, with Collection and ordinal enumerations. -/
theorem zfcMinus : ZFCMinus universeL.{u} := ⟨zfMinus,wellOrder⟩

end
end Square.Constructible
