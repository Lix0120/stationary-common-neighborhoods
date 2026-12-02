import StationaryPH.Iteration.ProductRelation

namespace Forcing.GenericFilterName
open Set FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {M V : Set ZFSet.{u}} {S P Q Y : Type u} [Preorder P] [Preorder Q] [Preorder S] [OrderTop S]
variable {w : P → ZFSet.{u}} {v : Q → ZFSet.{u}} {y : Y → ZFSet.{u}}

def readName (g : GenericFilterName M w S) (a : SubsetName P Y) (y : Y → ZFSet.{u}) : Name S :=
  SubsetName.toName {i : Y × S | ∃ p, (i.1,p) ∈ a ∧ g.mem i.2 p} y

def transportTags {E : Set P} (f : E → Q) (a : SubsetName P Y) : SubsetName Q Y :=
  {j | ∃ i : E, ∃ p, (j.1,p) ∈ a ∧ i.1 ≤ p ∧ f i = j.2}

omit [Preorder Q] in
theorem transportTags_mem (W : ZFCMinus M) (hw : Function.Injective w) (ord : orderCode w ∈ M)
    {E : Set P} (f : E → Q) (graph_mem : graph (w ∘ Subtype.val) (v ∘ f) ∈ M)
    (a : SubsetName P Y) (ha : Threading.tagRelation w y a ∈ M) :
    Threading.tagRelation v y (transportTags f a) ∈ M := by
  let left (j : a) := ZFSet.pair (y j.1.1) (w j.1.2)
  let right (i : E) := ZFSet.pair (w i.1) (v (f i))
  let u := prodCode left right
  have range : ZFSet.range u ∈ M := range_prodCode left right ▸ W.prod_mem ha graph_mem
  let z := Term.input (v := u) (W := M)
  let t (i : a × E) := ZFSet.pair (w i.2.1) (w i.1.1.2)
  let b (i : a × E) := ZFSet.pair (y i.1.1.1) (v (f i.2))
  have tt : Term M u t := by simpa only [u,t,left,right,prodCode,firstCoord_pair,secondCoord_pair] using z.second.first.pair z.first.second
  have bt : Term M u b := by simpa only [u,b,left,right,prodCode,firstCoord_pair,secondCoord_pair] using z.first.first.pair z.second.second
  have img := restrict_image W.separationReplacement range tt bt ord
  have eq : ZFSet.range (fun i : {i : a × E // t i ∈ orderCode w} => b i.1) = Threading.tagRelation v y (transportTags f a) := by
    ext x; rw [ZFSet.mem_range,Threading.tagRelation,mem_subsetCode]
    constructor
    · rintro ⟨⟨⟨j,i⟩,hi⟩,h⟩
      exact ⟨(j.1.1,f i),⟨i,j.1.2,j.2,(pair_mem_orderCode hw _ _).1 hi,rfl⟩,h⟩
    · rintro ⟨⟨k,q⟩,⟨i,p,hp,hl,he⟩,hx⟩
      change f i = q at he; subst q; exact ⟨⟨(⟨(k,p),hp⟩,i),(pair_mem_orderCode hw _ _).2 hl⟩,hx⟩
  exact eq ▸ img

theorem readName_transport (g : GenericFilterName M w S) (H : GenericFilterName V v S)
    (W : ZFCMinus M) (m : PosetIn M w) (hw : Function.Injective w) {E : Set P}
    (em : subsetCode w E ∈ M) (ed : ∀ p, ∃ q ∈ E, q ≤ p) (f : E → Q)
    (hf : ∀ s i, H.mem s (f i) ↔ g.mem s i.1)
    (a : SubsetName P Y) (y : Y → ZFSet.{u}) (s : S) :
    (H.readName (transportTags f a) y).ForcesEq (g.readName a y) s := by
  constructor
  · rintro ⟨⟨k,t⟩,q,⟨i,p,hp,hl,he⟩,hm⟩ u _ hu
    change f i = q at he; subst q
    exact ⟨u,le_rfl,⟨(k,t),p,hp,g.up hl ((hf t i).1 hm)⟩,hu,Name.forcesEq_refl _ _⟩
  · rintro ⟨⟨k,t⟩,p,hp,hm⟩ u _ hu
    obtain ⟨b,hb,i,⟨hi,hp'⟩,hg⟩ := g.meets_below W m hw _ (DenseIso.below_mem W m hw em p)
      (g.mono hu hm) (fun x hx => by obtain ⟨i,hi,hix⟩ := ed x; exact ⟨i,hix,hi,hix.trans hx⟩)
    exact ⟨b,hb,⟨(k,b),f ⟨i,hi⟩,⟨⟨i,hi⟩,p,hp,hp',rfl⟩,(hf b ⟨i,hi⟩).2 hg⟩,le_rfl,Name.forcesEq_refl _ _⟩

end
end Forcing.GenericFilterName

namespace Forcing.PartialProduct
open Set FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {M V : Set ZFSet.{u}} {P Q R B S Y : Type u} [Preorder P] [OrderTop P] [Preorder Q] [OrderTop Q]
variable [Preorder R] [OrderTop R] [Preorder B] [Preorder S] [OrderTop S] [Small.{u} M]
variable (A : PartialProduct M P Q R)
variable {v : B → ZFSet.{u}}

/-- A nice name on an isomorphic dense suborder, with its values in the product extension. -/
theorem readName_in_product (ax : A.r ∘ (fun p => A.π.symm (p,⊤)) = A.w)
    (H : GenericFilterName (extension M A.w A.G) A.v S) (g : GenericFilterName V v S)
    (W : ZFCMinus V) (m : PosetIn V v) (hv : Function.Injective v) {E : Set B}
    (em : subsetCode v E ∈ V) (ed : ∀ p, ∃ q ∈ E, q ≤ p) (f : E → Q)
    (hf : ∀ s i, H.mem s (f i) ↔ g.mem s i.1)
    (graph_mem : graph (v ∘ Subtype.val) (A.v ∘ f) ∈ extension M A.w A.G) (ord : orderCode v ∈ extension M A.w A.G)
    (a : SubsetName B Y) (y : Y → ZFSet.{u}) (ha : Threading.tagRelation v y a ∈ extension M A.w A.G) (s : S) :
    (g.readName a y).ForcesMem (A.namedProduct H).model s := by
  let NG := A.pP.extension_zfc A.model A.hw A.generic
  have ht := GenericFilterName.transportTags_mem NG hv ord f graph_mem a ha
  have hm := A.niceName_in_namedProduct ax H y _ ht s
  exact Name.forcesMem_congr (g.readName_transport H W m hv em ed f hf a y s) (Name.forcesEq_refl _ _) hm

end
end Forcing.PartialProduct
