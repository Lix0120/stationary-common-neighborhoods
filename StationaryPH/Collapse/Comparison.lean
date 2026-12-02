import StationaryPH.Collapse.Branches
import Mathlib.Order.Hom.Set

namespace Collapse

open Set Cardinal Threading
universe u
variable {μ κ : Cardinal.{u}} {A : Type u} [AddCommGroup A]
private abbrev I (μ : Cardinal) := μ.ord.toType
private abbrev K (κ : Cardinal) := κ.ord.toType
variable (hμ : μ.IsRegular) (hκ : κ.IsRegular) (hm : μ ≤ κ)

private noncomputable def seqOf (p : Position (levels (A := A) hμ.aleph0_le hκ hm)) : Sequence (I μ) (K κ) :=
  ⟨p.level,p.node.seq⟩

/-- The tree of equal heights embeds into the product of D and the partial-function collapse. -/
noncomputable def toProduct :
    Position (levels (A := A) hμ.aleph0_le hκ hm) ↪o Paired (K κ) A × Condition μ (K κ) := by
  let f (p : Position (levels (A := A) hμ.aleph0_le hκ hm)) :=
    (p.node.pair,Sequence.toCondition hμ.aleph0_le (seqOf hμ hκ hm p))
  refine OrderEmbedding.ofMapLEIff f (fun p q => ⟨fun hp => ?_,fun hp => ?_⟩)
  · obtain ⟨h,he⟩ := (Sequence.toCondition hμ.aleph0_le).le_iff_le.mp hp.2
    refine ⟨h,Level.ext he ?_⟩
    have eqn : heightOf hμ.aleph0_le hκ hm (Tree.cutSeq h p.node.seq) = q.node.pair.condition.height :=
      (congrArg (heightOf _ _ _) he).trans q.node.eq_height.symm
    have haux {d q : Paired (K κ) A} (hd : d ≤ q) {b : K κ} (hb : b = q.condition.height) :
        d.cut (hb.le.trans hd.condition.height) = q := by subst b; exact Paired.cut_eq_of_le hd
    exact haux hp.1 eqn
  · obtain ⟨h,he⟩ := hp
    have hs := congrArg (fun t : Level (A := A) hμ.aleph0_le hκ hm q.level => t.seq) he
    have hd := congrArg (fun t : Level (A := A) hμ.aleph0_le hκ hm q.level => t.pair) he
    refine ⟨?_,(Sequence.toCondition hμ.aleph0_le).monotone ⟨h,hs⟩⟩
    change p.node.pair ≤ q.node.pair
    exact (Paired.le_cut _ ((heightOf_cut _ _ _ h p.node.seq).trans_eq p.node.eq_height.symm)).trans_eq hd

theorem toProduct_dense (z : Paired (K κ) A × Condition μ (K κ)) :
    ∃ p, toProduct (A := A) hμ hκ hm p ≤ z := by
  classical
  obtain ⟨a,ha⟩ := Extraction.exists_strict_bound hμ z.2.small
  let s (x : Iic a) := if h : x.val ∈ z.2.dom then z.2.value ⟨x.val,h⟩ else z.1.condition.height
  have h : a ∉ z.2.dom := fun h => (lt_irrefl a) (ha a h)
  have he : s ⟨a,le_refl a⟩ = z.1.condition.height := dif_neg h
  let η := heightOf hμ.aleph0_le hκ hm s
  have hη : z.1.condition.height ≤ η := he ▸ le_heightOf _ _ _ s ⟨a,le_refl a⟩
  obtain ⟨d,hd,hz⟩ := Paired.lower_at (fun _ : Unit => z.1) (fun _ _ _ => le_rfl) η (fun _ => hη)
  exact ⟨⟨a,s,d,hd⟩,hz (),fun x hx => (ha x hx).le,fun x => dif_pos x.prop⟩

include hμ hκ hm in
/-- The right-hand forcing equivalence in (7.1), as an order isomorphism of dense suborders. -/
theorem paired_collapse_equivalence (hu : ℵ₀ < κ) (hp : κ ^< κ ≤ κ) (hA : #A ≤ κ) :
    ∃ (E : Set (Paired (K κ) A × Condition μ (K κ))) (F : Set (Condition μ (K κ))),
      (∀ p, ∃ q ∈ E, q ≤ p) ∧ (∀ p, ∃ q ∈ F, q ≤ p) ∧ Nonempty (E ≃o F) := by
  let T := levels (A := A) hμ.aleph0_le hκ hm
  let e := toProduct (A := A) hμ hκ hm
  let c := Sequence.toCondition (K := K κ) hμ.aleph0_le
  let b := Tree.codeIso T (K := K κ) (levels_fiberCard hu hp hA)
  haveI : Nonempty (K κ) := mk_ne_zero_iff.mp ((aleph0_pos.trans hu).trans_eq (mk_ord_toType _).symm).ne'
  refine ⟨range e,range c,fun p => ?_,fun p => ?_,⟨(OrderEmbedding.orderIso (f := e)).symm.trans (b.trans (OrderEmbedding.orderIso (f := c)))⟩⟩
  · obtain ⟨s,hs⟩ := toProduct_dense hμ hκ hm p
    exact ⟨e s,⟨s,rfl⟩,hs⟩
  · obtain ⟨s,hs⟩ := Sequence.dense hμ p
    exact ⟨c s,⟨s,rfl⟩,hs⟩

end Collapse
