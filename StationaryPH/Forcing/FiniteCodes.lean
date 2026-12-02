import StationaryPH.Forcing.OrdinalPairing
import StationaryPH.Forcing.ModelChoice
import StationaryPH.Ultrapower
import Mathlib.Data.Set.Finite.Lemmas

namespace Forcing.SetFormula
open Set Cardinal Ordinal FirstOrder Extraction.InternalSets
universe u
noncomputable section
namespace FiniteCodes
variable {K : Type u} [LinearOrder K] [WellFoundedLT K] {W : Set ZFSet.{u}}

private def decode (e : K × K ≃ K) : ℕ → K → Finset K
  | 0, _ => ∅
  | n+1, i => insert (e.symm i).1 (decode e n (e.symm i).2)

omit [WellFoundedLT K] in
private theorem decode_surjective [Nonempty K] (e : K × K ≃ K) (F : Finset K) : ∃ n i, decode e n i = F := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0,Classical.arbitrary K,rfl⟩
  | @insert a s _ ih =>
    obtain ⟨n,i,rfl⟩ := ih
    exact ⟨n+1,e (a,i),by simp only [decode,e.symm_apply_apply]⟩

omit [WellFoundedLT K] in
private theorem decode_graph (modW : ZFCMinus W) {v : K → ZFSet.{u}} (hv : Function.Injective v)
    (hK : ZFSet.range v ∈ W) (e : K × K ≃ K) (he : graph (prodCode v v) (v ∘ e) ∈ W) (n : ℕ) :
    graph v (fun i => finCode v (decode e n i)) ∈ W := by
  let ops := modW.separationReplacement
  have hi := Term.inv (.param he) (Term.input (W := W) (v := v))
  have hval (z : K) : inverseValueAt (graph (prodCode v v) (v ∘ e)) (v z) = prodCode v v (e.symm z) := by
    convert inverseValueAt_graph (v := prodCode v v) (hf := hv.comp e.injective) (e.symm z) using 1
    simp
  have hL : Term W v (fun i => v (e.symm i).1) := by simpa only [hval,prodCode,firstCoord_pair] using hi.first
  have hR : Term W v (fun i => v (e.symm i).2) := by simpa only [hval,prodCode,secondCoord_pair] using hi.second
  induction n with
  | zero =>
    have h0 : finCode v (∅ : Finset K) = ∅ := by apply ZFSet.ext; intro z; simp [finCode]
    exact ops.image_mem hK (Term.pair .input (.param (h0.symm ▸ modW.empty_mem)))
  | succ n ih =>
    have hprev := InternalFunction.term hv (⟨_,ih⟩ : InternalFunction W v)
    apply ops.image_mem hK
    apply Term.pair .input
    simpa only [decode,finCode_insert] using hL.insert (hprev.subst (fun i => (e.symm i).2) hR)

omit [WellFoundedLT K] in
private theorem enumeration [Infinite K] (modW : ZFCMinus W) (hω : ClosedOmega W) {v : K → ZFSet.{u}}
    (hv : Function.Injective v) (hK : ZFSet.range v ∈ W) (e : K × K ≃ K)
    (he : graph (prodCode v v) (v ∘ e) ∈ W) :
    ∃ (E : ZFSet.{u}) (_ : E ∈ W) (s : K → Finset K → Prop),
      (∀ i F, ZFSet.pair (v i) (finCode v F) ∈ E ↔ s i F) ∧
      (∀ F, ∃ i, s i F) ∧ (∀ i F H, s i F → s i H → F = H) ∧
      (∀ z ∈ E, ∃ i F, ZFSet.pair (v i) (finCode v F) = z) := by
  let T := Infinite.natEmbedding K
  let code (n : ℕ) (i : K) := e (T n,i)
  let H (n : ℕ) := graph (v ∘ code n) (fun i => finCode v (decode e n i))
  have hH (n : ℕ) : H n ∈ W := by
    have ht : v (T n) ∈ W := modW.transitive hK (ZFSet.mem_range.2 ⟨_,rfl⟩)
    have htag : Term W v (v ∘ code n) := by
      have h := Term.app (.param he) (Term.pair (.param ht) (Term.input (W := W) (v := v)))
      have heval (i : K) : valueAt (graph (prodCode v v) (v ∘ e)) (ZFSet.pair (v (T n)) (v i)) = v (code n i) :=
        valueAt_graph (prodCode_injective hv hv) (T n,i)
      simpa only [heval] using h
    exact modW.separationReplacement.image_mem hK (htag.pair (InternalFunction.term hv
      (⟨_,decode_graph modW hv hK e he n⟩ : InternalFunction W v)))
  let E := ZFSet.sUnion (ZFSet.range H)
  have hE : E ∈ W := modW.union_mem (graphRange_graph natCode H ▸ modW.separationReplacement.range_mem (hω H hH))
  let s i F := ∃ n j, code n j = i ∧ decode e n j = F
  have hmem (z : ZFSet.{u}) : z ∈ E ↔ ∃ n i, ZFSet.pair (v (code n i)) (finCode v (decode e n i)) = z := by
    constructor
    · intro h; obtain ⟨_,hn,hz⟩ := ZFSet.mem_sUnion.1 h
      obtain ⟨n,rfl⟩ := ZFSet.mem_range.1 hn
      obtain ⟨i,hi⟩ := ZFSet.mem_range.1 hz
      exact ⟨n,i,hi⟩
    · rintro ⟨n,i,rfl⟩
      exact ZFSet.mem_sUnion_of_mem (ZFSet.mem_range.2 ⟨i,rfl⟩ : _ ∈ H n) (ZFSet.mem_range.2 ⟨n,rfl⟩)
  refine ⟨E,hE,s,?_,?_,?_,?_⟩
  · intro i F
    simp only [hmem,ZFSet.pair_inj,hv.eq_iff,(finCode_injective hv).eq_iff]; rfl
  · intro F
    obtain ⟨n,i,rfl⟩ := decode_surjective e F
    exact ⟨code n i,n,i,rfl,rfl⟩
  · rintro _ _ _ ⟨n,i,rfl,rfl⟩ ⟨m,j,h,rfl⟩
    have hm := T.injective (congrArg Prod.fst (e.injective h))
    have hj : j = i := congrArg Prod.snd (e.injective h)
    rw [hm,hj]
  · intro z hz
    obtain ⟨n,i,rfl⟩ := (hmem z).1 hz
    exact ⟨_,_,rfl⟩

private theorem finiteGraph [Infinite K] (modW : ZFCMinus W) (hω : ClosedOmega W)
    (hK : ZFSet.range (ordinalValue (K := K)) ∈ W) (e : K × K ≃ K)
    (he : graph (prodCode ordinalValue ordinalValue) (ordinalValue ∘ e) ∈ W) :
    ∃ g : Finset K ↪ K, graph (finCode ordinalValue) (ordinalValue ∘ g) ∈ W := by
  let v := ordinalValue (K := K)
  let w := finCode v
  obtain ⟨E,hE,s,hm,hs,hu,hshape⟩ := enumeration modW hω ordinalValue_injective hK e he
  let g (F : Finset K) := wellFounded_lt.min {i | s i F} (hs F)
  have hg (F : Finset K) : s (g F) F := wellFounded_lt.min_mem {i | s i F} (hs F)
  have hmin (F : Finset K) {i : K} (hi : s i F) : g F ≤ i := wellFounded_lt.min_le (s := {j | s j F}) hi
  have inj : Function.Injective g := fun F H h => hu (g H) F H (h ▸ hg F) (hg H)
  have hr : graphRange E = ZFSet.range w := by
    apply ZFSet.ext; intro z
    rw [graphRange,ZFSet.mem_sep,ZFSet.mem_range]
    constructor
    · rintro ⟨_,x,hx⟩
      obtain ⟨i,F,heq⟩ := hshape _ hx
      exact ⟨F,(ZFSet.pair_inj.1 heq).2⟩
    · rintro ⟨F,rfl⟩
      have h := (hm (g F) F).2 (hg F)
      refine ⟨?_,_,h⟩
      apply ZFSet.mem_sUnion_of_mem (z := ({v (g F),w F} : ZFSet)) (ZFSet.mem_pair.2 (Or.inr rfl))
      exact ZFSet.mem_sUnion_of_mem (ZFSet.mem_pair.2 (Or.inr rfl)) h
  let D : W := ⟨ZFSet.range w,hr ▸ modW.separationReplacement.range_mem hE⟩
  let φ : Fml (Unit ⊕ (Unit ⊕ Unit)) :=
    hasEdge (.inr (.inr ())) (.inr (.inl ())) (.inl ()) ⊓ allIn (.inr (.inl ())) fun k t =>
      (hasEdge (k (.inr (.inr ()))) t (k (.inl ()))).not
  let ρ (_ : Unit) : W := ⟨E,hE⟩
  have real (x y : W) : φ.Realize (relationEnv x y ρ) ↔
      ZFSet.pair y.1 x.1 ∈ E ∧ ∀ t ∈ y.1, ZFSet.pair t x.1 ∉ E := by
    simp only [φ,Language.Formula.realize_inf,realize_hasEdge modW.transitive,realize_allIn modW.transitive,
      Language.Formula.realize_not,relationEnv,extend,Sum.elim_inl,Sum.elim_inr,ρ]
  have heval (F : Finset K) (x y : W) (hx : x.1 = w F) :
      φ.Realize (relationEnv x y ρ) ↔ y.1 = v (g F) := by
    rw [real,hx]
    constructor
    · rintro ⟨hy,hlt⟩
      obtain ⟨i,F',hi⟩ := hshape _ hy
      obtain ⟨hy',hf⟩ := ZFSet.pair_inj.1 hi
      have heF : F' = F := finCode_injective ordinalValue_injective hf
      subst F'
      have hsi : s i F := (hm _ _).1 (hy'.symm ▸ hy)
      rw [← hy']
      exact congrArg v (le_antisymm (le_of_not_gt (fun h => hlt _ (hy' ▸ (ordinalValue_mem_of_lt h)) ((hm _ _).2 (hg F)))) (hmin F hsi))
    · intro hy
      rw [hy]
      refine ⟨(hm _ _).2 (hg F),?_⟩
      intro t ht h
      obtain ⟨i,hi,rfl⟩ := mem_ordinalValue_iff.1 ht
      exact (not_lt_of_ge (hmin F ((hm _ _).1 h))) hi
  obtain ⟨f,hf,hh⟩ := modW.uniformize φ ρ D (fun x hx => by
    obtain ⟨F,he'⟩ := ZFSet.mem_range.1 hx
    exact ⟨⟨v (g F),modW.transitive hK (ZFSet.mem_range.2 ⟨_,rfl⟩)⟩,(heval F x _ he'.symm).2 rfl⟩)
  let idx (F : Finset K) : D.1.toSet := ⟨w F,show w F ∈ ZFSet.range w from ZFSet.mem_range.2 ⟨F,rfl⟩⟩
  have hvf (F : Finset K) : (f (idx F)).1 = v (g F) := (heval F _ _ rfl).1 (hh (idx F))
  have heq : graph (finCode v) (v ∘ g) = graph Subtype.val (fun x => (f x).1) := by
    apply ZFSet.ext; intro z
    rw [graph,graph,ZFSet.mem_range,ZFSet.mem_range]
    constructor
    · rintro ⟨F,rfl⟩
      exact ⟨idx F,congrArg (ZFSet.pair (w F)) (hvf F)⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨F,hx⟩ := ZFSet.mem_range.1 x.2
      obtain rfl : idx F = x := Subtype.ext hx
      exact ⟨F,congrArg (ZFSet.pair (w F)) (hvf F).symm⟩
  exact ⟨⟨g,inj⟩,heq.symm ▸ hf⟩

/-- In a countably closed transitive model containing κ, the ordinal pairing
and a bijection between finite subsets of κ and κ have graphs in the model. -/
def coding {κ : Cardinal.{u}} (modW : ZFCMinus W) (hω : ClosedOmega W) (hu : ℵ₀ ≤ κ)
    (hK : ZFSet.range (ordinalValue (K := κ.ord.toType)) ∈ W) : Coding W (ordinalValue (K := κ.ord.toType)) := by
  let K := κ.ord.toType
  letI : Infinite K := Cardinal.infinite_iff.2 (by simpa only [K,mk_ord_toType] using hu)
  let v := ordinalValue (K := K)
  let w := finCode v
  have hw : Function.Injective w := finCode_injective ordinalValue_injective
  let e := (OrdinalPairing.pairing hu).toEquiv
  have he := OrdinalPairing.graph_mem modW hu hK
  let g := Classical.choose (finiteGraph modW hω hK e he)
  have hg : graph w (v ∘ g) ∈ W := Classical.choose_spec (finiteGraph modW hω hK e he)
  let r (F H : Finset K) := g F < g H
  let emb : r ↪r ((· < ·) : K → K → Prop) := ⟨g,Iff.rfl⟩
  letI : IsWellOrder (Finset K) r := emb.isWellOrder
  have orderType : type r = κ.ord := by
    apply le_antisymm
    · exact emb.ordinal_type_le.trans_eq (type_toType _)
    · rw [Cardinal.ord_le,card_type,mk_finset_of_infinite,mk_ord_toType]
  let q := Classical.choice (type_eq.1 (orderType.trans (type_toType κ.ord).symm))
  have hD : ZFSet.range w ∈ W := by
    have h : ZFSet.range (fun F => firstCoord (ZFSet.pair (w F) (v (g F)))) ∈ W :=
      modW.separationReplacement.image_mem hg (.first .input)
    simpa only [firstCoord_pair] using h
  let d := prodCode w w
  let hprod := modW.separationReplacement.prod_mem hD hD
  have hd : ZFSet.range d ∈ W := by rw [show d = _ from rfl,range_prodCode]; exact hprod
  have tL : Term W d (fun p => v (g p.1)) := by
    have h := Term.app (.param hg) (Term.input (W := W) (v := d)).first
    simpa only [d,prodCode,firstCoord_pair,valueAt_graph hw,Function.comp_apply] using h
  have tR : Term W d (fun p => v (g p.2)) := by
    have h := Term.app (.param hg) (Term.input (W := W) (v := d)).second
    simpa only [d,prodCode,secondCoord_pair,valueAt_graph hw,Function.comp_apply] using h
  let R := subsetCode d {p | r p.1 p.2}
  have hR : R ∈ W := by simpa only [R,r,v,ordinalValue_mem] using modW.separationReplacement.sep_mem hd tL tR
  let wf : WellFounded r := IsWellFounded.wf
  have hc := modW.collapse_graph_mem w hD wf ⟨R,hR⟩ (fun F H => val_mem_subsetCode (prodCode_injective hw hw) (a := (F,H)))
  have heq : collapse r wf = v ∘ q := by
    funext F
    apply collapse_eq
    · intro a b; exact q.map_rel_iff.symm.trans ordinalValue_mem.symm
    · intro F z hz
      obtain ⟨i,_,rfl⟩ := mem_ordinalValue_iff.1 hz
      obtain ⟨H,rfl⟩ := q.surjective i
      exact ⟨H,rfl⟩
  exact ⟨e,q.toEquiv,he,heq ▸ hc⟩

end FiniteCodes
end
end Forcing.SetFormula
