import StationaryPH.Forcing.ModelOperations
import StationaryPH.Forcing.SetOperations
import Mathlib.SetTheory.Cardinal.Arithmetic

namespace Forcing.SetFormula
open Set Cardinal Ordinal Extraction.InternalSets
universe u
noncomputable section
variable {K : Type u} [LinearOrder K] [WellFoundedLT K]

namespace OrdinalPairing

/-- Order pairs by their maximum, then by their first and second coordinates. -/
def Before (p q : K × K) : Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (max p.1 p.2,p) (max q.1 q.2,q)

instance : IsWellOrder (K × K) Before :=
  (show Before ↪r Prod.Lex ((· < ·) : K → K → Prop) (Prod.Lex (· < ·) (· < ·)) from
    ⟨⟨fun p => (max p.1 p.2,p),fun _ _ h => congrArg Prod.snd h⟩,Iff.rfl⟩).isWellOrder

omit [WellFoundedLT K] in
theorem before_iff (p q : K × K) :
    Before p q ↔ max p.1 p.2 < max q.1 q.2 ∨
      max p.1 p.2 = max q.1 q.2 ∧ (p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2) := by
  simp only [Before,Prod.lex_def]

variable {κ : Cardinal.{u}}
private abbrev Vtx (κ : Cardinal) := κ.ord.toType

theorem orderType (hκ : ℵ₀ ≤ κ) : type (Before (K := Vtx κ)) = κ.ord := by
  let K := Vtx κ
  letI : NoMaxOrder K := Cardinal.noMaxOrder hκ
  have bound (q : K × K) : typein Before q < κ.ord := by
    let m := max q.1 q.2
    obtain ⟨d,hd⟩ := exists_gt m
    have small : #(Iic m) < κ := (mk_le_mk_of_subset (Iic_subset_Iio.mpr hd)).trans_lt (mk_Iio_ord_toType d)
    have hm (p : {p : K × K // Before p q}) : max p.1.1 p.1.2 ≤ m := by
      rcases (before_iff p.1 q).1 p.2 with h | ⟨h,_⟩
      exacts [h.le,h.le]
    let f (p : {p : K × K // Before p q}) : Iic m × Iic m :=
      (⟨p.1.1,(le_max_left _ _).trans (hm p)⟩,⟨p.1.2,(le_max_right _ _).trans (hm p)⟩)
    have hf : Function.Injective f := fun _ _ he => Subtype.ext
      (Prod.ext (congrArg (fun z : Iic m × Iic m => z.1.val) he) (congrArg (fun z : Iic m × Iic m => z.2.val) he))
    rw [Cardinal.lt_ord,← type_subrel,card_type]
    apply (mk_le_of_injective hf).trans_lt
    simpa only [mk_prod,Cardinal.lift_id] using mul_lt_of_lt hκ small small
  apply le_antisymm
  · by_contra! h
    obtain ⟨q,hq⟩ := typein_surj Before h
    have hq' := bound q
    rw [hq] at hq'; exact lt_irrefl _ hq'
  · simp only [Cardinal.ord_le,card_type,mk_prod,mk_ord_toType,Cardinal.lift_id,mul_eq_self hκ,le_refl]

/-- The ordinal pairing on an infinite initial ordinal. -/
def pairing {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    Before (K := Vtx κ) ≃r ((· < ·) : Vtx κ → Vtx κ → Prop) :=
  Classical.choice (type_eq.1 ((orderType hκ).trans (type_toType κ.ord).symm))

private theorem ordinalValue_max (a b : K) : ordinalValue (max a b) = ordinalValue a ∪ ordinalValue b := by
  have hsub {a b : K} (h : a ≤ b) : ordinalValue a ⊆ ordinalValue b := by
    intro x hx
    obtain ⟨c,hc,rfl⟩ := mem_ordinalValue_iff.1 hx
    exact ordinalValue_mem_of_lt (hc.trans_le h)
  apply ZFSet.ext; intro z; rw [ZFSet.mem_union]
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact ⟨Or.inr,fun H => H.elim (fun hz => hsub h hz) id⟩
  · rw [max_eq_left h]
    exact ⟨Or.inl,fun H => H.elim id (fun hz => hsub h hz)⟩

private theorem before_mem {M : Set ZFSet.{u}} (modM : ZFCMinus M)
    (hd : ZFSet.range (ordinalValue (K := K)) ∈ M) :
    subsetCode (prodCode (prodCode ordinalValue ordinalValue) (prodCode ordinalValue ordinalValue))
      {p : (K × K) × K × K | Before p.1 p.2} ∈ M := by
  let v := ordinalValue (K := K)
  let w := prodCode v v
  let z := prodCode w w
  have hw : Function.Injective w := prodCode_injective ordinalValue_injective ordinalValue_injective
  have hz : Function.Injective z := prodCode_injective hw hw
  have hD : ZFSet.range w ∈ M := by simpa only [w,range_prodCode] using modM.prod_mem hd hd
  have hZ : ZFSet.range z ∈ M := by simpa only [z,range_prodCode] using modM.prod_mem hD hD
  let Z := (K × K) × K × K
  let a (p : Z) := p.1.1
  let b (p : Z) := p.1.2
  let c (p : Z) := p.2.1
  let d (p : Z) := p.2.2
  let m (p : Z) := max (a p) (b p)
  let n (p : Z) := max (c p) (d p)
  let coords :=  Term.input (W := M) (v := z)
  have ta : Term M z (v ∘ a) := by simpa only [z,w,prodCode,firstCoord_pair] using coords.first.first
  have tb : Term M z (v ∘ b) := by simpa only [z,w,prodCode,firstCoord_pair,secondCoord_pair] using coords.first.second
  have tc : Term M z (v ∘ c) := by simpa only [z,w,prodCode,firstCoord_pair,secondCoord_pair] using coords.second.first
  have td : Term M z (v ∘ d) := by simpa only [z,w,prodCode,secondCoord_pair] using coords.second.second
  have tm : Term M z (v ∘ m) := by
    change Term M z (fun p => ordinalValue (max (a p) (b p)))
    simpa only [ordinalValue_max] using ta.union tb
  have tn : Term M z (v ∘ n) := by
    change Term M z (fun p => ordinalValue (max (c p) (d p)))
    simpa only [ordinalValue_max] using tc.union td
  have lt_mem {f g : Z → K} (tf : Term M z (v ∘ f)) (tg : Term M z (v ∘ g)) :
      subsetCode z {p | f p < g p} ∈ M := by
    simpa only [v,Function.comp_apply,ordinalValue_mem] using modM.separationReplacement.sep_mem hZ tf tg
  have eq_mem {f g : Z → K} (tf : Term M z (v ∘ f)) (tg : Term M z (v ∘ g)) :
      subsetCode z {p | f p = g p} ∈ M := by
    simpa only [v,Function.comp_apply,ordinalValue_injective.eq_iff] using modM.separationReplacement.sep_eq hZ tf tg
  have disj {s t : Set Z} (hs : subsetCode z s ∈ M) (ht : subsetCode z t ∈ M) :
      subsetCode z (s ∪ t) ∈ M := by
    rw [subsetCode_union]; exact union_mem_model modM.separationReplacement hs ht
  have conj {s t : Set Z} (hs : subsetCode z s ∈ M) (ht : subsetCode z t ∈ M) :
      subsetCode z (s ∩ t) ∈ M := by
    rw [subsetCode_inter hz]; exact inter_mem_model modM.separationReplacement hs ht
  have h := disj (lt_mem tm tn) (conj (eq_mem tm tn) (disj (lt_mem ta tc) (conj (eq_mem ta tc) (lt_mem tb td))))
  simpa only [before_iff] using h

/-- Every transitive model of ZFC⁻ containing the initial ordinal contains the same pairing. -/
theorem graph_mem {M : Set ZFSet.{u}} (modM : ZFCMinus M) (hκ : ℵ₀ ≤ κ)
    (hd : ZFSet.range (ordinalValue (K := Vtx κ)) ∈ M) :
    graph (prodCode ordinalValue ordinalValue) (ordinalValue ∘ (pairing hκ)) ∈ M := by
  let v := ordinalValue (K := Vtx κ)
  let w := prodCode v v
  have hw : Function.Injective w := prodCode_injective ordinalValue_injective ordinalValue_injective
  have hD : ZFSet.range w ∈ M := by simpa only [w,range_prodCode] using modM.prod_mem hd hd
  let R := subsetCode (prodCode w w) {p | Before p.1 p.2}
  have hR := before_mem modM hd
  let wf : WellFounded (Before (K := Vtx κ)) := IsWellFounded.wf
  have g := modM.collapse_graph_mem w hD wf ⟨R,hR⟩ (fun a b => val_mem_subsetCode (prodCode_injective hw hw) (a := (a,b)))
  have eqn : collapse Before wf = v ∘ (pairing hκ) := by
    funext a
    apply collapse_eq
    · intro b c
      rw [Function.comp_apply,Function.comp_apply,ordinalValue_mem]
      exact (pairing hκ).map_rel_iff.symm
    · intro b z hz
      obtain ⟨i,_,rfl⟩ := mem_ordinalValue_iff.1 hz
      obtain ⟨j,rfl⟩ := (pairing hκ).surjective i
      exact ⟨j,rfl⟩
  rw [eqn] at g
  exact g

end OrdinalPairing
end
end Forcing.SetFormula
