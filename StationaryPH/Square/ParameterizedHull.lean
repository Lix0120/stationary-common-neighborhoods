import StationaryPH.Square.OneParameter

namespace Square.Jensen.OrdinalPairs
open Set Function
open Constructible (ordinal ordinal_rank_eq rank_ordinal ordinal_isOrdinal)
open Skolem (image WitnessClosed)
open scoped Ordinal
universe u
noncomputable section

namespace Enumeration
variable {α : Ordinal.{u}} (E : Enumeration α)

def pairArg (i : Index α) (p : (level α).toSet) : (level α).toSet :=
  ⟨ZFSet.pair (ord i) p.1,Closed.pairCode (level_closed α) (ord_mem i) p.2⟩

def seed (p : (level α).toSet) : Set ZFSet.{u} := Set.range (fun i : Index α => (pairArg i p).1)

structure Parameter (E : Enumeration α) where
  param : (level α).toSet
  relation : SigmaDef.Pred.{u} (Fin 3)
  definable : SigmaDef relation
  graph (i y : (level α).toSet) :
    relation α ∅ ![param,i,y] ↔ ∃ j : Index α, i.1 = ord j ∧ y.1 = coords (E.unpair j)

def parameter (ne : (level α).toSet.Nonempty) : Parameter E := by
  choose p U d h using E.definable.oneParameter ne
  let f (j : Option (Fin 2)) : Fin 3 := j.elim 0 Fin.succ
  refine ⟨p,_,d.map f,fun i y => ?_⟩
  have e : ![p,i,y] ∘ f = Projection.add ![i,y] p := by
    funext j; rcases j with _|j
    · rfl
    · fin_cases j <;> rfl
  change U α ∅ (![p,i,y] ∘ f) ↔ _
  rw [e]; exact h ![i,y]

variable {E}

private theorem Parameter.atVars (P : Parameter E) {ι : Type} (a b c : ι) :
    SigmaDef (fun δ A (v : ι → (level δ).toSet) => P.relation δ A ![v a,v b,v c]) := by
  apply (P.definable.map ![a,b,c]).congr
  intro δ A v
  have e : v ∘ ![a,b,c] = ![v a,v b,v c] := by funext j; fin_cases j <;> rfl
  rw [e]

private theorem Parameter.image_pairs (P : Parameter E) :
    ∀ x ∈ image ∅ α (seed P.param), ∀ y ∈ image ∅ α (seed P.param), ZFSet.pair x y ∈ image ∅ α (seed P.param) := by
  rintro _ ⟨i,s,x,⟨j,ej⟩,hi,rfl⟩ _ ⟨k,t,y,⟨l,el⟩,hk,rfl⟩
  obtain ⟨m,em⟩ := E.onto (j,l)
  let V := Fin 2 ⊕ Fin 9
  let a : Fin 2 → V := Sum.inl
  let b : Fin 9 → V := Sum.inr
  let R := (SigmaDef.pair.{u} (a 1) (b 0) (b 1)).conj ((P.atVars (b 1) (b 0) (b 2)).conj
    ((SigmaDef.pair (b 2) (b 3) (b 4)).conj ((SigmaDef.pair (b 5) (b 3) (b 1)).conj
    ((SigmaDef.pair (b 6) (b 4) (b 1)).conj ((SigmaDef.graph i (b 5) (b 7)).conj
    ((SigmaDef.graph k (b 6) (b 8)).conj (SigmaDef.pair (a 0) (b 7) (b 8))))))))
  obtain ⟨index,H⟩ := R.exTuple.witness
  let O (z : Index α) : (level α).toSet := ⟨ord z,ord_mem z⟩
  let C : (level α).toSet := ⟨coords (j,l),coords_mem _⟩
  let z : (level α).toSet := ⟨ZFSet.pair x.1 y.1,Closed.pairCode (level_closed α) x.2 y.2⟩
  let f : Fin 9 → (level α).toSet := ![O m,P.param,C,O j,O l,s,t,x,y]
  have ph := (P.graph (O m) C).2 ⟨m,rfl,(congrArg coords em).symm⟩
  obtain ⟨out,hout,v,ep,hr,hc,hj,hl,hi',hk',ez⟩ := H α ∅ (Skolem.amenable_empty _) (pairArg m P.param)
    ⟨z,f,rfl,ph,rfl,ej.symm,el.symm,hi,hk,rfl⟩
  change ZFSet.pair (ord m) P.param.1 = ZFSet.pair (v 0).1 (v 1).1 at ep
  obtain ⟨e0,e1⟩ := ZFSet.pair_inj.1 ep
  change P.relation α ∅ ![v 1,v 0,v 2] at hr
  rw [show v 1 = P.param from Subtype.ext e1.symm] at hr
  obtain ⟨h,eh,eC⟩ := (P.graph (v 0) (v 2)).1 hr
  have he : m = h := ord_inj α (e0.trans eh)
  rw [← he,em] at eC
  change (v 2).1 = ZFSet.pair (v 3).1 (v 4).1 at hc
  obtain ⟨e3,e4⟩ := ZFSet.pair_inj.1 (hc.symm.trans eC)
  change (v 5).1 = ZFSet.pair (v 3).1 (v 1).1 at hj
  change (v 6).1 = ZFSet.pair (v 4).1 (v 1).1 at hl
  change Skolem.value ∅ α i (v 5) = some (v 7) at hi'
  change Skolem.value ∅ α k (v 6) = some (v 8) at hk'
  change out.1 = ZFSet.pair (v 7).1 (v 8).1 at ez
  rw [show v 5 = s from Subtype.ext (hj.trans ((congrArg₂ ZFSet.pair e3 e1.symm).trans ej))] at hi'
  rw [show v 6 = t from Subtype.ext (hl.trans ((congrArg₂ ZFSet.pair e4 e1.symm).trans el))] at hk'
  rw [Option.some.inj (hi'.symm.trans hi),Option.some.inj (hk'.symm.trans hk)] at ez
  exact ⟨index,pairArg m P.param,out,⟨m,rfl⟩,hout,ez⟩

/-- Every element of Jα is h(i,⟨ξ,p⟩), using one parameter p for the
Σ₁ enumeration of ordinal pairs. -/
theorem Parameter.image_eq (P : Parameter E) : image ∅ α (seed P.param) = (level α).toSet := by
  apply Set.Subset.antisymm (Skolem.image_subset _ _ _)
  intro x hx
  have pos : 0 < α := lt_of_le_of_ne (Ordinal.zero_le _) (fun e => ZFSet.not_mem_empty _ (level_zero ▸ e ▸ hx))
  have θpos : 0 < ω*α := by simpa only [mul_zero] using Ordinal.mul_lt_mul_of_pos_left pos Ordinal.omega0_pos
  let X := image ∅ α (seed P.param)
  have sub : seed P.param ⊆ (level α).toSet := by rintro _ ⟨i,rfl⟩; exact (pairArg i P.param).2
  have ne : (seed P.param).Nonempty := ⟨_,⟨⟨0,θpos⟩,rfl⟩⟩
  have hc : WitnessClosed ∅ X α := Skolem.witnessClosed (Skolem.amenable_empty _) (Skolem.image_subset _ _ _)
    (ne.mono (Skolem.subset_image (Skolem.amenable_empty _) sub)) P.image_pairs (Skolem.image_closed (Skolem.amenable_empty _))
  have rud := @WitnessClosed.rud _ _ _ hc (Skolem.image_subset _ _ _)
  have levels (ξ : Ordinal.{u}) (lt : ξ < ω*α) : aux ξ ∈ X := by
    let V := Fin 2 ⊕ Fin 2
    let a : Fin 2 → V := Sum.inl
    let b : Fin 2 → V := Sum.inr
    let rel := ((SigmaDef.pair.{u} (a 1) (b 0) (b 1)).conj (SigmaDef.auxLevel (b 0) (a 0))).exTuple
    obtain ⟨k,h⟩ := rel.witness
    let i : Index α := ⟨ξ,lt⟩
    let O : (level α).toSet := ⟨ord i,ord_mem i⟩
    let y : (level α).toSet := ⟨aux ξ,auxHistory.state_mem lt⟩
    obtain ⟨z,hz,f,e,_,ez⟩ := h α ∅ (Skolem.amenable_empty _) (pairArg i P.param)
      ⟨y,![O,P.param],rfl,ordinal_isOrdinal _,congrArg aux (rank_ordinal ξ).symm⟩
    change ZFSet.pair (ord i) P.param.1 = ZFSet.pair (f 0).1 (f 1).1 at e
    change z.1 = aux (f 0).1.rank at ez
    have e0 : (f 0).1 = ordinal ξ := (ZFSet.pair_inj.1 e).1.symm
    rw [e0,rank_ordinal] at ez
    exact ⟨k,pairArg i P.param,z,⟨i,rfl⟩,hz,ez⟩
  obtain ⟨t,et⟩ := (Expression.mem_level_iff α x).1 hx
  rw [← et]; clear et
  induction t with
  | leaf β =>
    change level β.1 ∈ X
    exact aux_omega_mul β.1 ▸ levels (ω*β.1) (Ordinal.mul_lt_mul_of_pos_left β.2 Ordinal.omega0_pos)
  | node k _ _ _ h1 h2 h3 => exact Basis.of_closed rud k h1 h2 h3

end Enumeration
end
end Square.Jensen.OrdinalPairs
