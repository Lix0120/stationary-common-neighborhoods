import StationaryPH.Iteration.PairedInModel

namespace Threading.Material
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {K A : Type u} [LinearOrder K] [WellFoundedLT K] [AddCommGroup A] (c : A ↪ ZFSet.{u}) {M : Set ZFSet.{u}}

theorem pairedOrder_iff (p q : Paired K A) : p ≤ q ↔
    q.condition.code (entryCoding c) ⊆ p.condition.code (entryCoding c) ∧ threadRows c q.rows ⊆ threadRows c p.rows := by
  rw [Approx.code_subset]
  constructor
  · intro h; refine ⟨h.condition,?_⟩
    intro z hz; obtain ⟨⟨a,x⟩,rfl⟩ := ZFSet.mem_range.1 hz
    exact (row_mem c p.rows ⟨a.1,a.2.trans h.condition.height⟩ x _).2 (congrFun (h.rows a) x)
  · rintro ⟨h,rows⟩
    refine ⟨h,fun a => funext fun x => (row_mem c p.rows ⟨a.1,a.2.trans h.height⟩ x _).1 (rows ((row_mem c q.rows a x _).2 rfl))⟩

private def productSubsetF {α : Type} (s t : α) : Fml α := exSets fun i a => exSets fun j b =>
  exSets fun k a' => exSets fun l b' => isPair (l (k (j (i s)))) (l (k (j a))) (l (k b)) ⊓
    isPair (l (k (j (i t)))) (l a') b' ⊓ isSubset (l a') (l (k (j a))) ⊓ isSubset b' (l (k b))

theorem paired_order_mem_of {J : Type u} (f : J → Paired K A) (W : ZFCMinus M) (hc : ZFSet.range (pairedCode c ∘ f) ∈ M) :
    subsetCode (prodCode (pairedCode c ∘ f) (pairedCode c ∘ f)) {i | f i.1 ≤ f i.2} ∈ M := by
  apply W.relation_mem (pairedCode c ∘ f) (pairedCode c ∘ f) hc hc (fun a b => f a ≤ f b) (productSubsetF (.inl 0) (.inl 1)) (fun _ : Unit => ⟨_,W.empty_mem⟩)
  intro p q
  simp only [productSubsetF,realize_exSets,Language.Formula.realize_inf,realize_isPair W.transitive,realize_isSubset W.transitive,
    extend,Sum.elim_inl,Sum.elim_inr,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Matrix.head_cons,Function.comp_apply,pairedCode,ZFSet.pair_inj,pairedOrder_iff c]
  constructor
  · rintro ⟨a,b,x,y,⟨⟨⟨ha,hb⟩,hx,hy⟩,h⟩,h'⟩; exact ⟨by simpa only [ha,hx] using h,by simpa only [hb,hy] using h'⟩
  · intro h
    have H (q : J) := coordinates_mem W.transitive hc (show ZFSet.pair _ _ ∈ ZFSet.range (pairedCode c ∘ f) from ZFSet.mem_range.2 ⟨q,rfl⟩)
    exact ⟨⟨_,(H p).1⟩,⟨_,(H p).2⟩,⟨_,(H q).1⟩,⟨_,(H q).2⟩,⟨⟨⟨rfl,rfl⟩,rfl,rfl⟩,h.1⟩,h.2⟩

theorem paired_order_mem (W : ZFCMinus M) (hc : ZFSet.range (pairedCode (K := K) c) ∈ M) : orderCode (pairedCode (K := K) c) ∈ M :=
  paired_order_mem_of c id W hc

end
end Threading.Material

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
variable {M : Set ZFSet.{u}} {P Q : Type u} [Preorder P] [Preorder Q]

/-- The product of two material partial orders. -/
theorem posetIn_prod (W : ZFCMinus M) {w : P → ZFSet.{u}} {v : Q → ZFSet.{u}} (m : PosetIn M w) (n : PosetIn M v)
    : PosetIn M (prodCode w v) := by
  have car : ZFSet.range (prodCode w v) ∈ M := range_prodCode w v ▸ W.prod_mem m.carrier n.carrier
  refine ⟨fun p => W.pairCode_mem (m.conditions p.1) (n.conditions p.2),car,?_⟩
  let a (i : {p : P × P | p.1 ≤ p.2}) := prodCode w w i.1
  let b (i : {p : Q × Q | p.1 ≤ p.2}) := prodCode v v i.1
  let f := prodCode a b
  have h : ZFSet.range f ∈ M := range_prodCode a b ▸ W.prod_mem m.order n.order
  let x := Term.input (W := M) (v := f)
  have im := W.termImage_mem h ((x.first.first.pair x.second.first).pair (x.first.second.pair x.second.second))
  have eq : ZFSet.range (fun i => ZFSet.pair (ZFSet.pair (firstCoord (firstCoord (f i))) (firstCoord (secondCoord (f i))))
    (ZFSet.pair (secondCoord (firstCoord (f i))) (secondCoord (secondCoord (f i))))) = orderCode (prodCode w v) := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_range,orderCode,mem_subsetCode]
    simp only [f,a,b,prodCode,firstCoord_pair,secondCoord_pair]
    constructor
    · rintro ⟨⟨⟨⟨p,r⟩,hp⟩,⟨⟨q,s⟩,hq⟩⟩,he⟩; exact ⟨((p,q),r,s),⟨hp,hq⟩,he⟩
    · rintro ⟨⟨⟨p,q⟩,⟨r,s⟩⟩,h,he⟩; exact ⟨(⟨(p,r),h.1⟩,⟨(q,s),h.2⟩),he⟩
  exact eq ▸ im

end Forcing.SetFormula
