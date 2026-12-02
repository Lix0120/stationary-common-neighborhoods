import StationaryPH.Iteration.NodeLabels

namespace Collapse.Tree
open Set Cardinal FirstOrder Extraction.InternalSets Forcing Forcing.SetFormula
universe u
noncomputable section
variable {μ κ : Cardinal.{u}} {T : Tree μ.ord.toType} {M : Set ZFSet.{u}}
variable (idx : Position T ↪ κ.ord.toType) (hc : ∀ a (H : T.History a), #(T.Fiber H) = κ)
private abbrev lab {a : μ.ord.toType} (t : T.Node a) := Position.ordinalLabel idx hc t

/-- The level-preserving isomorphism with the sequence tree, using ordinal labels in each fiber. -/
def ordinalIso : Position T ≃o Sequence μ.ord.toType κ.ord.toType where
  toFun p := ⟨p.level,T.labeled (lab idx hc) p.node⟩
  invFun p := ⟨p.level,(T.labeledEquiv (lab idx hc) (Position.ordinalLabel_bijective idx hc) p.level).symm p.node⟩
  left_inv p := congrArg (Position.mk p.level) ((T.labeledEquiv (lab idx hc) (Position.ordinalLabel_bijective idx hc) p.level).symm_apply_apply p.node)
  right_inv p := congrArg (Position.mk p.level) ((T.labeledEquiv (lab idx hc) (Position.ordinalLabel_bijective idx hc) p.level).apply_symm_apply p.node)
  map_rel_iff' := by
    intro p q
    constructor
    · rintro ⟨h,he⟩
      exact ⟨h,T.labeled_injective _ (Position.ordinalLabel_bijective idx hc) q.level ((T.labeled_res _ h p.node).trans he)⟩
    · rintro ⟨h,he⟩
      exact ⟨h,(T.labeled_res _ h p.node).symm.trans (congrArg (T.labeled (lab idx hc)) he)⟩

variable (hm : ℵ₀ ≤ μ) (w : Position T ↪ ZFSet.{u})
private abbrev outCode (p : Position T) := Levy.Embedding.coordinateCode (Sequence.toCondition hm (ordinalIso idx hc p))

/-- The graph of the tree isomorphism is in the model containing the tree, its levels, and its κ-enumeration. -/
theorem ordinalIso_graph_mem (W : ZFCMinus M) (hk : Levy.ordinalSet κ ∈ M)
    (nodes : ZFSet.range w ∈ M) (order : orderCode w ∈ M) (rank : graph w (ordinalValue ∘ idx) ∈ M)
    (level : graph w (ordinalValue ∘ Position.level) ∈ M) : graph w (outCode idx hc hm) ∈ M := by
  have labels := Position.labelSet_graph_mem idx w W nodes order rank
  let tag (p : Position T) := Levy.tag (Levy.ordinalSet κ) (ordinalValue p.level) (Position.labelSet idx p)
  let D := {p : Position T × Position T | p.1 ≤ p.2}
  let f (p : D) := prodCode w w p.1
  let g (p : D) := ZFSet.pair (w p.1.1) (tag p.1.2)
  have lev (p : D) : valueAt (graph w (ordinalValue ∘ Position.level)) (secondCoord (f p)) = ordinalValue p.1.2.level := by
    change valueAt _ (secondCoord (ZFSet.pair _ _)) = _; rw [secondCoord_pair]; exact valueAt_graph (f := ordinalValue ∘ Position.level) w.injective _
  have lb (p : D) : valueAt (graph w (Position.labelSet idx)) (secondCoord (f p)) = Position.labelSet idx p.1.2 := by
    change valueAt _ (secondCoord (ZFSet.pair _ _)) = _; rw [secondCoord_pair]; exact valueAt_graph w.injective _
  have first (p : D) : firstCoord (f p) = w p.1.1 := firstCoord_pair _ _
  have terms : Term M f g := by
    have l := Term.app (Term.param (v := f) level) Term.input.second
    have b := Term.app (Term.param (v := f) labels) Term.input.second
    simpa only [g,tag,Levy.tag,lev,lb,first] using Term.pair (Term.input (W := M) (v := f)).first ((Term.pair (.param hk) l).pair b)
  have hg := W.termImage_mem (show ZFSet.range f ∈ M from order) terms
  have eq (p : Position T) : sectionAt (ZFSet.range g) (w p) = outCode idx hc hm p := by
    apply ZFSet.ext; intro z
    rw [mem_sectionAt,ZFSet.mem_range,outCode,Levy.Embedding.coordinateCode,ZFSet.mem_range]
    constructor
    · rintro ⟨⟨⟨a,b⟩,hle⟩,he⟩
      obtain ⟨hp,hv⟩ := ZFSet.pair_inj.1 he
      have ha : a = p := w.injective hp
      subst a
      obtain ⟨k,hb⟩ := hle
      let i : Iic p.level := ⟨b.level,k⟩
      refine ⟨i,?_⟩
      change Levy.tag _ _ (ordinalValue (lab idx hc (T.res k p.node))) = _
      rw [hb,Position.ordinalLabel_val]; exact hv
    · rintro ⟨i,rfl⟩
      let q : Position T := ⟨i.1,T.res i.2 p.node⟩
      refine ⟨⟨(p,q),i.2,rfl⟩,?_⟩
      change ZFSet.pair (w p) (Levy.tag _ _ (Position.labelSet idx q)) = ZFSet.pair (w p) (Levy.tag _ _ (ordinalValue (lab idx hc q.node)))
      rw [Position.ordinalLabel_val]
  have h := W.termImage_mem nodes (Term.pair .input (Term.fiber (.param hg) .input))
  simpa only [eq] using h

end
end Collapse.Tree
