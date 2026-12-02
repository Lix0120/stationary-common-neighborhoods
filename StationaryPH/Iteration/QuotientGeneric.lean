import StationaryPH.Iteration.DenseGeneric
import StationaryPH.Iteration.Cone

namespace Forcing.Projection
open Set FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {P D : Type u} [Preorder P] [Preorder D] {V : Set ZFSet.{u}}
variable {w : P → ZFSet.{u}} {v : D → ZFSet.{u}} {G : Set P}

def quotient (π : D → P) (G : Set P) := {d : D // π d ∈ G}
instance (π : D → P) (G : Set P) : Preorder (quotient π G) := inferInstanceAs (Preorder (Subtype _))

omit [Preorder P] [Preorder D] in
private theorem proj_mem (W : ZFCMinus V) (hv : Function.Injective v) (π : D → P)
    (hπ : graph v (w ∘ π) ∈ V) {S : Set D} (hs : subsetCode v S ∈ V) :
    subsetCode w (π '' S) ∈ V := by
  let a (i : S) := v i.1
  have h := W.separationReplacement.image_mem (show ZFSet.range a ∈ V from hs) (.app (.param hπ) .input)
  have eq : ZFSet.range (fun i : S => valueAt (graph v (w ∘ π)) (a i)) = subsetCode w (π '' S) := by
    ext z; rw [ZFSet.mem_range,mem_subsetCode]
    simp only [a,valueAt_graph hv,Function.comp_apply,mem_image]
    exact ⟨fun ⟨i,he⟩ => ⟨_,⟨i.1,i.2,rfl⟩,he⟩,fun ⟨_,⟨i,hi,rfl⟩,he⟩ => ⟨⟨i,hi⟩,he⟩⟩
  exact eq ▸ h

private theorem below_mem (W : ZFCMinus V) (order : PosetIn V v) (hv : Function.Injective v)
    {S : Set D} (hS : subsetCode v S ∈ V) (s : D) : subsetCode v {t | t ∈ S ∧ t ≤ s} ∈ V := by
  have h := Cone.subset_mem W order hv hS s
  have eq : subsetCode (fun i : Iic s => v i.1) {i | i.1 ∈ S} = subsetCode v {t | t ∈ S ∧ t ≤ s} := by
    ext z; simp only [mem_subsetCode,mem_setOf_eq]
    exact ⟨fun ⟨i,hi,he⟩ => ⟨i.1,⟨hi,i.2⟩,he⟩,fun ⟨i,⟨hi,hl⟩,he⟩ => ⟨⟨i,hl⟩,hi,he⟩⟩
  exact eq ▸ h

omit [Preorder P] [Preorder D] in
private theorem restricted_mem (W : ZFCMinus V) (hw : Function.Injective w) (hv : Function.Injective v)
    (π : D → P) (hπ : graph v (w ∘ π) ∈ V) (G : Set P) (hg : subsetCode w G ∈ V) {S : Set D}
    (hS : subsetCode v S ∈ V) : subsetCode (fun q : quotient π G => v q.1) {q | q.1 ∈ S} ∈ V := by
  let a (i : S) := v i.1
  have h := W.separationReplacement.sep_mem (show ZFSet.range a ∈ V from hS)
    (.app (.param hπ) .input) (.param hg)
  have eq : ZFSet.range (fun i : {i : S // valueAt (graph v (w ∘ π)) (a i) ∈ subsetCode w G} => a i.1) =
      subsetCode (fun q : quotient π G => v q.1) {q | q.1 ∈ S} := by
    ext z; rw [ZFSet.mem_range,mem_subsetCode]
    constructor
    · rintro ⟨⟨⟨i,hi⟩,hg⟩,rfl⟩
      have ht : π i ∈ G := by simpa only [a,valueAt_graph hv,Function.comp_apply,val_mem_subsetCode hw] using hg
      exact ⟨⟨i,ht⟩,hi,rfl⟩
    · rintro ⟨⟨i,hg⟩,hi,rfl⟩
      refine ⟨⟨⟨i,hi⟩,?_⟩,rfl⟩
      simpa only [a,valueAt_graph hv,Function.comp_apply,val_mem_subsetCode hw] using hg
  exact eq ▸ h

/-- A dense ground subset of D has a stronger member with projection in G below every condition of the quotient. -/
theorem quotient_dense (W : ZFCMinus V) (pP : PosetIn V w) (pD : PosetIn V v)
    (hw : Function.Injective w) (hv : Function.Injective v) (π : D → P) (mono : Monotone π)
    (hπ : graph v (w ∘ π) ∈ V) (lift : ∀ (s : D) (p : P), p ≤ π s → ∃ d ≤ s, π d ≤ p)
    (g : GenericOver V w G) (S : Set D) (hS : subsetCode v S ∈ V) (dense : ∀ p, ∃ q ≤ p, q ∈ S)
    (s : D) (hs : π s ∈ G) : ∃ q ≤ s, q ∈ S ∧ π q ∈ G := by
  let B := {d : D | d ∈ S ∧ d ≤ s}
  have refine (p : P) (hp : p ≤ π s) : ∃ b ≤ p, b ∈ π '' B := by
    obtain ⟨q,hq,hp'⟩ := lift s p hp
    obtain ⟨t,ht,hS⟩ := dense q
    exact ⟨π t,(mono ht).trans hp',t,⟨hS,ht.trans hq⟩,rfl⟩
  obtain ⟨_,hp,q,⟨hqS,hle⟩,rfl⟩ := PartialProduct.GenericOver.meets_below pP W hw g _
    (proj_mem W hv π hπ (below_mem W pD hv hS s)) hs refine
  exact ⟨q,hle,hqS,hp⟩

/-- If G is generic for P, a generic filter on the quotient of D by G is D-generic over V. -/
theorem generic [OrderTop P] (W : ZFCMinus V) (pP : PosetIn V w) (pD : PosetIn V v)
    (hw : Function.Injective w) (hv : Function.Injective v) (π : D → P) (mono : Monotone π)
    (hπ : graph v (w ∘ π) ∈ V) (lift : ∀ (s : D) (p : P), p ≤ π s → ∃ d ≤ s, π d ≤ p)
    (g : GenericOver V w G) {H : Set (quotient π G)}
    (h : GenericOver (extension V w G) (fun q : quotient π G => v q.1) H) :
    GenericOver V v (Subtype.val '' H) := by
  have sV := ground_subset_extension W (pP.conditions ⊤) (g.top_mem pP)
  have hG : subsetCode w G ∈ extension V w G :=
    ⟨genericTags.toName w,W.genericCode_mem w (pP.conditions ⊤) pP.carrier,val_generic _ _ (g.top_mem pP)⟩
  refine ⟨?_,?_,?_⟩
  · rintro a b hab ⟨i,hi,rfl⟩
    exact ⟨⟨b,g.up (mono hab) i.2⟩,h.up (show i ≤ ⟨b,g.up (mono hab) i.2⟩ from hab) hi,rfl⟩
  · rintro a ⟨i,hi,rfl⟩ b ⟨j,hj,rfl⟩
    obtain ⟨k,hk,hki,hkj⟩ := h.dir _ hi _ hj
    exact ⟨k.1,⟨k,hk,rfl⟩,hki,hkj⟩
  · intro S hS dense
    have ground := restricted_mem (pP.extension_zfc W hw g) hw hv π (sV hπ) G hG (sV hS)
    obtain ⟨q,hq,hqS⟩ := h.meets _ ground (fun s => by
      obtain ⟨q,hq,hqS,hGq⟩ := quotient_dense W pP pD hw hv π mono hπ lift g S hS dense s.1 s.2
      exact ⟨⟨q,hGq⟩,hq,hqS⟩)
    exact ⟨q.1,⟨q,hq,rfl⟩,hqS⟩

/-- A change of presentation with the same codes preserves genericity. -/
theorem generic_iso (e : P ≃o D) {H : Set P} (h : GenericOver V (v ∘ e) H) : GenericOver V v (e '' H) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ q hpq ⟨i,hi,rfl⟩
    exact ⟨e.symm q,h.up (e.le_iff_le.1 (by simpa using hpq)) hi,e.apply_symm_apply q⟩
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨k,hk,rfl⟩
    obtain ⟨t,ht,hti,htk⟩ := h.dir _ hi _ hk
    exact ⟨e t,⟨t,ht,rfl⟩,e.monotone hti,e.monotone htk⟩
  · intro D' hd dense
    have eq : subsetCode (v ∘ e) (e ⁻¹' D') = subsetCode v D' := by
      ext z; rw [mem_subsetCode,mem_subsetCode]
      exact ⟨fun ⟨i,hi,h⟩ => ⟨e i,hi,h⟩,fun ⟨i,hi,h⟩ => ⟨e.symm i,by simpa using hi,by simpa using h⟩⟩
    obtain ⟨p,hp,hit⟩ := h.meets _ (eq ▸ hd) (fun p => by
      obtain ⟨q,hq,hm⟩ := dense (e p)
      exact ⟨e.symm q,e.le_iff_le.1 (by simpa using hq),by simpa using hm⟩)
    exact ⟨e p,⟨p,hp,rfl⟩,hit⟩

end
end Forcing.Projection
