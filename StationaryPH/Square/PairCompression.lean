import StationaryPH.Square.LocalOperations

namespace Square.Jensen.OrdinalPairs
open Set Function Extraction.InternalSets
open Constructible (ordinal ordinal_isOrdinal ordinal_rank_eq rank_ordinal)
open scoped Ordinal
universe u
noncomputable section

/-- An injection ωα → ωγ whose graph is Σ₁ over Jα and whose range is in Jα. -/
structure Compression (α γ : Ordinal.{u}) where
  push : Index α → Index γ
  inj : Injective push
  definable : SigmaAt α (fun v : Fin 2 → (level α).toSet => ∃ i : Index α, (v 0).1 = ord i ∧ (v 1).1 = ord (push i))
  range_mem : ZFSet.range (fun i => ord (push i)) ∈ level α

private def imageTerm : Term (Fin 2) :=
  let r : Term (Fin 2) := .var 0
  let g : Term (Option (Option (Fin 2))) := .var (some (some 1))
  .union r (r.lift.image (g.app (Term.bound.lift.orderedPair Term.bound)))

private theorem mem_imageTerm (r g z : ZFSet.{u}) :
    z ∈ imageTerm.eval ![r,g] ↔ ∃ a ∈ r, ∃ b ∈ r, valueAt g (ZFSet.pair a b) = z := by
  simp only [imageTerm,Term.mem_eval_union,Term.eval_image,ZFSet.mem_range,Term.eval_app,Term.eval_orderedPair,Term.eval_lift]
  exact ⟨fun ⟨a,ha,b,h⟩ => ⟨a,ha,b.1,b.2,h⟩,fun ⟨a,ha,b,hb,h⟩ => ⟨a,ha,⟨b,hb⟩,h⟩⟩

open Classical in
private def decode {T U : Type*} (encode : T → U) (d : T) (x : U) := if h : ∃ t, encode t = x then h.choose else d

private theorem decode_code {T U : Type*} {encode : T → U} (inj : Injective encode) (d t : T) :
    decode encode d (encode t) = t := by
  classical
  have h : ∃ t', encode t' = encode t := ⟨t,rfl⟩
  rw [decode,dif_pos h]; exact inj h.choose_spec

private theorem decode_default {T U : Type*} (encode : T → U) (d : T) {x : U} (h : ¬ ∃ t, encode t = x) :
    decode encode d x = d := by classical rw [decode,dif_neg h]

namespace Compression

set_option maxHeartbeats 1200000 in
/-- Compress pairs into the smaller ordinal. Invert on the material range
and send the remaining ordinals to (0,0). -/
def enumeration {α γ : Ordinal.{u}} (lt : γ < α) (E : Enumeration γ) (C : Compression α γ) : Enumeration α := by
  choose g gi hg using E.inverse_mem
  let G := graph (coords (α := γ)) (fun p => ord (g p))
  have Gmem : G ∈ level α := level_mono (Order.succ_le_iff.2 lt) hg
  have val (p : Index γ × Index γ) : valueAt G (coords p) = ord (g p) := valueAt_graph (coords_inj γ) p
  have θlt : ω*γ < ω*α := Ordinal.mul_lt_mul_of_pos_left lt Ordinal.omega0_pos
  let f (p : Index α × Index α) : Index α := ⟨(g (C.push p.1,C.push p.2)).1,(g _).2.trans θlt⟩
  have fi : Injective f := by
    intro p q e
    have eq : g (C.push p.1,C.push p.2) = g (C.push q.1,C.push q.2) := Subtype.ext (congrArg (fun x : Index α => x.1) e)
    exact Prod.ext (C.inj (congrArg Prod.fst (gi eq))) (C.inj (congrArg Prod.snd (gi eq)))
  let r := ZFSet.range (fun i => ord (C.push i))
  let Y := ZFSet.range (fun p => ord (f p))
  have R : r ∈ level α := C.range_mem
  have Ymem : Y ∈ level α := by
    have e : imageTerm.eval ![r,G] = Y := by
      apply ZFSet.ext; intro z; rw [mem_imageTerm]
      constructor
      · rintro ⟨a,ha,b,hb,eq⟩
        obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 ha
        obtain ⟨j,rfl⟩ := ZFSet.mem_range.1 hb
        exact ZFSet.mem_range.2 ⟨(i,j),(val (C.push i,C.push j)).symm.trans eq⟩
      · intro hz; obtain ⟨p,rfl⟩ := ZFSet.mem_range.1 hz
        exact ⟨_,ZFSet.mem_range.2 ⟨p.1,rfl⟩,_,ZFSet.mem_range.2 ⟨p.2,rfl⟩,val (C.push p.1,C.push p.2)⟩
    exact e ▸ Closed.term (level_closed α) imageTerm ![r,G] (fun i => by fin_cases i <;> assumption)
  let zero : Index α := ⟨0,(Ordinal.zero_le _).trans_lt θlt⟩
  let d := (zero,zero)
  let V := Fin 2 ⊕ Fin 5
  let a : Fin 2 → V := Sum.inl
  let b : Fin 5 → V := Sum.inr
  let leg (i j : V) := C.definable.map ![i,j]
  let pos := ((SigmaAt.uniform _ (SigmaDef.pair.{u} (a 1) (b 0) (b 1))).conj
    ((leg (b 0) (b 2)).conj ((leg (b 1) (b 3)).conj
    ((SigmaAt.uniform _ (SigmaDef.pair (b 4) (b 2) (b 3))).conj (SigmaAt.appConst (b 4) (a 0) ⟨G,Gmem⟩))))).exTuple
  let neg := (SigmaAt.uniform _ (SigmaDef.ordinalVar.{u} (0 : Fin 2))).conj
    ((SigmaAt.notMemConst 0 ⟨Y,Ymem⟩).conj (SigmaAt.eqConst 1 ⟨coords d,coords_mem d⟩))
  refine ⟨decode f d,fun p => ⟨f p,decode_code fi d p⟩,(pos.disj neg).congr fun v => ?_⟩
  have posI (p : Index α × Index α) (hx : (v 0).1 = ord (f p)) (hy : (v 1).1 = coords p) :
      ∃ z : Fin 5 → (level α).toSet, (v 1).1 = ZFSet.pair (z 0).1 (z 1).1 ∧
      (∃ i : Index α, (z 0).1 = ord i ∧ (z 2).1 = ord (C.push i)) ∧
      (∃ i : Index α, (z 1).1 = ord i ∧ (z 3).1 = ord (C.push i)) ∧
      (z 4).1 = ZFSet.pair (z 2).1 (z 3).1 ∧ (v 0).1 = valueAt G (z 4).1 := by
    let u := (C.push p.1,C.push p.2)
    let up (x : Index γ) : (level α).toSet := ⟨ord x,level_mono lt.le (ord_mem x)⟩
    let z : Fin 5 → (level α).toSet := ![⟨_,ord_mem p.1⟩,⟨_,ord_mem p.2⟩,up u.1,up u.2,⟨coords u,level_mono lt.le (coords_mem _)⟩]
    exact ⟨z,hy,⟨p.1,rfl,rfl⟩,⟨p.2,rfl,rfl⟩,rfl,hx.trans (val u).symm⟩
  constructor
  · rintro (⟨z,hy,⟨i,ei,eu⟩,⟨j,ej,ev⟩,ep,hx⟩ | ⟨ho,no,e⟩)
    · let p := (i,j)
      change (v 1).1 = ZFSet.pair (z 0).1 (z 1).1 at hy
      change (z 4).1 = ZFSet.pair (z 2).1 (z 3).1 at ep
      change (v 0).1 = valueAt G (z 4).1 at hx
      have ey : (v 1).1 = coords p := hy.trans (congrArg₂ ZFSet.pair ei ej)
      have ee : (z 4).1 = coords (C.push i,C.push j) := ep.trans (congrArg₂ ZFSet.pair eu ev)
      exact ⟨f p,hx.trans ((congrArg (valueAt G) ee).trans (val _)),(decode_code fi d p).symm ▸ ey⟩
    · have hlt := (ordinal_mem_level α (v 0).1.rank).1 (by rw [ordinal_rank_eq ho]; exact (v 0).2)
      let k : Index α := ⟨(v 0).1.rank,hlt⟩
      have hk : (v 0).1 = ord k := (ordinal_rank_eq ho).symm
      have hn : ¬∃ p, f p = k := by
        rintro ⟨p,he⟩; exact no (ZFSet.mem_range.2 ⟨p,(congrArg ord he).trans hk.symm⟩)
      exact ⟨k,hk,(decode_default f d hn).symm ▸ congrArg Subtype.val e⟩
  · rintro ⟨k,hk,hy⟩
    by_cases hit : ∃ p, f p = k
    · obtain ⟨p,rfl⟩ := hit
      exact Or.inl (posI p hk (decode_code fi d p ▸ hy))
    · apply Or.inr
      refine ⟨hk ▸ ordinal_isOrdinal _,?_,Subtype.ext (decode_default f d hit ▸ hy)⟩
      intro hm
      obtain ⟨p,ep⟩ := ZFSet.mem_range.1 hm
      exact hit ⟨p,ord_inj α (ep.trans hk)⟩

end Compression
end
end Square.Jensen.OrdinalPairs
