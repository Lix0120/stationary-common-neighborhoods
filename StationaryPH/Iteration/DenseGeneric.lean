import StationaryPH.Iteration.Valuation
import StationaryPH.Forcing.ProductProjection

namespace Forcing.DenseIso
open Set FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {P Q : Type u} [Preorder P] [Preorder Q] {M N : Set ZFSet.{u}}
variable {w : P → ZFSet.{u}} {v : Q → ZFSet.{u}} {E : Set P} {F : Set Q}

def code (w : P → ZFSet.{u}) (v : Q → ZFSet.{u}) (e : E ≃o F) :=
  graph (fun i : E => w i.1) (fun i => v (e i).1)

def image (e : E ≃o F) (G : Set P) : Set Q := {q | ∃ i : E, i.1 ∈ G ∧ (e i).1 ≤ q}

def pre (e : E ≃o F) (D : Set Q) : Set P := {p | ∃ i : E, i.1 = p ∧ ∃ q ∈ D, (e i).1 ≤ q}

theorem pre_mem (W : ZFCMinus M) (m : PosetIn M w) (n : PosetIn M v)
    (hw : Function.Injective w) (hv : Function.Injective v) (e : E ≃o F) (he : code w v e ∈ M)
    (D : Set Q) (hd : subsetCode v D ∈ M) : subsetCode w (pre e D) ∈ M := by
  let args : Fin 4 → M := ![⟨ZFSet.range v,n.carrier⟩,⟨code w v e,he⟩,⟨orderCode v,n.order⟩,⟨subsetCode v D,hd⟩]
  let φ : Fml (Unit ⊕ Fin 4) := exIn (.inr 0) fun i y => hasEdge (i (.inr 1)) (i (.inl ())) y ⊓
    exIn (i (.inr 3)) fun j z => hasEdge (j (i (.inr 2))) (j y) z
  apply m.subset_mem_of_formula W φ args
  intro p
  simp only [φ,realize_exIn W.transitive,Language.Formula.realize_inf,realize_hasEdge W.transitive,
    extend,Sum.elim_inl,Sum.elim_inr,exists_prop]
  change (∃ y ∈ ZFSet.range v, ZFSet.pair (w p) y ∈ code w v e ∧
    ∃ z ∈ subsetCode v D, ZFSet.pair y z ∈ orderCode v) ↔ _
  constructor
  · rintro ⟨y,_,h,z,hz,hlt⟩
    obtain ⟨i,hi,rfl⟩ := pair_mem_graph.1 h
    obtain ⟨q,hq,rfl⟩ := mem_subsetCode.1 hz
    exact ⟨i,hw hi,q,hq,(pair_mem_orderCode hv _ _).1 hlt⟩
  · rintro ⟨i,rfl,q,hq,hi⟩
    exact ⟨_,ZFSet.mem_range.2 ⟨_,rfl⟩,pair_mem_graph.2 ⟨i,rfl,rfl⟩,_,mem_subsetCode.2 ⟨q,hq,rfl⟩,(pair_mem_orderCode hv _ _).2 hi⟩

theorem image_mem (W : ZFCMinus M) (n : PosetIn M v)
    (hw : Function.Injective w) (hv : Function.Injective v) (e : E ≃o F) (he : code w v e ∈ M)
    (G : Set P) (hg : subsetCode w G ∈ M) : subsetCode v (image e G) ∈ M := by
  let args : Fin 4 → M := ![⟨subsetCode w G,hg⟩,⟨ZFSet.range v,n.carrier⟩,⟨code w v e,he⟩,⟨orderCode v,n.order⟩]
  let φ : Fml (Unit ⊕ Fin 4) := exIn (.inr 0) fun i x => exIn (i (.inr 1)) fun j y =>
    hasEdge (j (i (.inr 2))) (j x) y ⊓ hasEdge (j (i (.inr 3))) y (j (i (.inl ())))
  apply n.subset_mem_of_formula W φ args
  intro q
  simp only [φ,realize_exIn W.transitive,Language.Formula.realize_inf,realize_hasEdge W.transitive,
    extend,Sum.elim_inl,Sum.elim_inr,exists_prop]
  change (∃ x ∈ subsetCode w G, ∃ y ∈ ZFSet.range v, ZFSet.pair x y ∈ code w v e ∧
    ZFSet.pair y (v q) ∈ orderCode v) ↔ _
  constructor
  · rintro ⟨x,hx,y,_,h,hl⟩
    obtain ⟨i,rfl,rfl⟩ := pair_mem_graph.1 h
    exact ⟨i,(val_mem_subsetCode hw).1 hx,(pair_mem_orderCode hv _ _).1 hl⟩
  · rintro ⟨i,hg,hi⟩
    exact ⟨_,(val_mem_subsetCode hw).2 hg,_,ZFSet.mem_range.2 ⟨_,rfl⟩,pair_mem_graph.2 ⟨i,rfl,rfl⟩,(pair_mem_orderCode hv _ _).2 hi⟩

theorem domain_mem (W : ZFCMinus M) (e : E ≃o F) (he : code w v e ∈ M) : subsetCode w E ∈ M := by
  have h := W.separationReplacement.image_mem (show ZFSet.range (fun i : E => ZFSet.pair (w i.1) (v (e i).1)) ∈ M from he) (.first .input)
  simpa only [firstCoord_pair] using h

theorem code_symm_mem (W : ZFCMinus M) (e : E ≃o F) (he : code w v e ∈ M) : code v w e.symm ∈ M := by
  let t (i : E) := ZFSet.pair (w i.1) (v (e i).1)
  have h := W.separationReplacement.image_mem (show ZFSet.range t ∈ M from he) (.pair (.second .input) (.first .input))
  have eq : ZFSet.range (fun i : E => ZFSet.pair (secondCoord (t i)) (firstCoord (t i))) = code v w e.symm := by
    apply ZFSet.ext; intro z
    simp only [t,secondCoord_pair,firstCoord_pair,code,graph,ZFSet.mem_range]
    exact ⟨fun ⟨i,hi⟩ => ⟨e i,by simpa using hi⟩,fun ⟨j,hj⟩ => ⟨e.symm j,by simpa using hj⟩⟩
  exact eq ▸ h

theorem below_mem (W : ZFCMinus M) (m : PosetIn M w) (hw : Function.Injective w)
    (hE : subsetCode w E ∈ M) (p : P) : subsetCode w {q | q ∈ E ∧ q ≤ p} ∈ M := by
  let t (i : E) := ZFSet.pair (w i.1) (w p)
  let a (i : E) := w i.1
  have h := restrict_image (a := a) (t := t) W.separationReplacement hE
    (.pair .input (.param (m.conditions p))) .input m.order
  have he := restrict_image_eq (S := E) w id (fun q => q ≤ p) t a (orderCode w)
    (fun i => pair_mem_orderCode hw i.1 p) (fun _ => rfl)
  simpa only [he,id_eq,exists_eq_right_right] using h

private theorem refine_filter (W : ZFCMinus M) (m : PosetIn M w) (hw : Function.Injective w)
    {G : Set P} (g : GenericOver M w G) (hE : subsetCode w E ∈ M)
    (dense : ∀ p, ∃ q ∈ E, q ≤ p) {p : P} (hp : p ∈ G) : ∃ i : E, i.1 ∈ G ∧ i.1 ≤ p := by
  obtain ⟨q,hq,heq,hl⟩ := PartialProduct.GenericOver.meets_below m W hw g _ (below_mem W m hw hE p) hp (fun t ht => by
    obtain ⟨q,hq,hl⟩ := dense t
    exact ⟨q,hl,hq,hl.trans ht⟩)
  exact ⟨⟨q,heq⟩,hq,hl⟩

/-- Transport of a generic filter along an isomorphism of dense suborders in M. -/
theorem generic (W : ZFCMinus M) (m : PosetIn M w) (n : PosetIn M v)
    (hw : Function.Injective w) (hv : Function.Injective v) (e : E ≃o F) (he : code w v e ∈ M)
    (dE : ∀ p, ∃ q ∈ E, q ≤ p) (dF : ∀ p, ∃ q ∈ F, q ≤ p) {G : Set P}
    (g : GenericOver M w G) : GenericOver M v (image e G) := by
  refine ⟨fun _ _ h ⟨i,hi,hl⟩ => ⟨i,hi,hl.trans h⟩,?_,?_⟩
  · rintro p ⟨i,hi,hip⟩ q ⟨j,hj,hjq⟩
    obtain ⟨s,hs,hsi,hsj⟩ := g.dir _ hi _ hj
    obtain ⟨k,hk,hks⟩ := refine_filter W m hw g (domain_mem W e he) dE hs
    exact ⟨(e k).1,⟨k,hk,le_rfl⟩,(show (e k).1 ≤ (e i).1 from e.monotone (hks.trans hsi)).trans hip,(show (e k).1 ≤ (e j).1 from e.monotone (hks.trans hsj)).trans hjq⟩
  · intro D hd dense
    obtain ⟨_,hp,i,rfl,q,hq,hi⟩ := g.meets _ (pre_mem W m n hw hv e he D hd) (fun p => by
      obtain ⟨s,hs,hsp⟩ := dE p
      obtain ⟨q,hq,hqD⟩ := dense (e ⟨s,hs⟩).1
      obtain ⟨r,hr,hrq⟩ := dF q
      let k := e.symm ⟨r,hr⟩
      have hr' : (e k).1 = r := congrArg Subtype.val (e.apply_symm_apply _)
      have hks : k ≤ (⟨s,hs⟩ : E) := e.le_iff_le.mp (show (e k).1 ≤ _ from hr' ▸ hrq.trans hq)
      exact ⟨k.1,(show k.1 ≤ s from hks).trans hsp,k,rfl,q,hqD,hr' ▸ hrq⟩)
    exact ⟨q,⟨i,hp,hi⟩,hq⟩

theorem image_symm (W : ZFCMinus M) (m : PosetIn M w) (hw : Function.Injective w)
    (e : E ≃o F) (he : code w v e ∈ M) (dE : ∀ p, ∃ q ∈ E, q ≤ p)
    {G : Set P} (g : GenericOver M w G) : image e.symm (image e G) = G := by
  ext p
  constructor
  · rintro ⟨k,⟨i,hi,hik⟩,hl⟩
    have hk : i ≤ e.symm k := e.le_iff_le.mp (by simpa using (show e i ≤ k from hik))
    exact g.up ((show i.1 ≤ (e.symm k).1 from hk).trans hl) hi
  · intro hp
    obtain ⟨i,hi,hl⟩ := refine_filter W m hw g (domain_mem W e he) dE hp
    exact ⟨e i,⟨i,hi,le_rfl⟩,by simpa using hl⟩

private theorem filter_mem [OrderTop P] (W : ZFCMinus M) (m : PosetIn M w) {G : Set P}
    (gen : GenericOver M w G) : subsetCode w G ∈ extension M w G :=
  ⟨genericTags.toName w,W.genericCode_mem w (m.conditions ⊤) m.carrier,val_generic _ _ (gen.top_mem m)⟩

private theorem poset_mono (m : PosetIn M w) (sub : M ⊆ N) : PosetIn N w :=
  ⟨fun p => sub (m.conditions p),sub m.carrier,sub m.order⟩

/-- The dense isomorphism gives the same generic extension on both sides of (7.1). -/
theorem extension_eq [OrderTop P] [OrderTop Q] (W : ZFCMinus M) (m : PosetIn M w) (n : PosetIn M v)
    (hw : Function.Injective w) (hv : Function.Injective v) (e : E ≃o F) (he : code w v e ∈ M)
    (dE : ∀ p, ∃ q ∈ E, q ≤ p) (dF : ∀ p, ∃ q ∈ F, q ≤ p) {G : Set P}
    (g : GenericOver M w G) : extension M w G = extension M v (image e G) := by
  let H := image e G
  have h := generic W m n hw hv e he dE dF g
  have gM := m.extension_zfc W hw g
  have hM := n.extension_zfc W hv h
  have subG := ground_subset_extension W (m.conditions ⊤) (g.top_mem m)
  have subH := ground_subset_extension W (n.conditions ⊤) (h.top_mem n)
  have hGin := image_mem hM (poset_mono m subH) hv hw e.symm (subH (code_symm_mem W e he)) H (filter_mem W n h)
  rw [show image e.symm H = G from image_symm W m hw e he dE g] at hGin
  exact Subset.antisymm (extension_subset_of_generic_mem hM subH hw hGin)
    (extension_subset_of_generic_mem gM subG hv (image_mem gM (poset_mono n subG) hw hv e (subG he) G (filter_mem W m g)))

end
end Forcing.DenseIso
