import StationaryPH.Square.FiniteOrdinalAddition

namespace Square.Jensen.OrdinalPairs
open Set Function Extraction.InternalSets
open Constructible (ordinal ordinal_isOrdinal ordinal_rank_eq rank_ordinal mem_ordinal)
open scoped Ordinal
universe u
noncomputable section

private theorem tail_lt {ν i : Ordinal.{u}} (h : i < ν+ω) : i-ν < ω := Ordinal.sub_lt_of_lt_add h Ordinal.omega0_pos

private theorem omega_le_height {γ : Ordinal.{u}} (nz : 0 < γ) : ω ≤ ω*γ := by
  have h : 1 ≤ γ := Ordinal.one_le_iff_ne_zero.2 nz.ne'
  simpa only [mul_one] using (mul_le_mul_left' h ω)

private def split {γ : Ordinal.{u}} (nz : 0 < γ) (i : Index (Order.succ γ)) : Index γ × Index γ := open Classical in
  let ν := ω*γ
  if h : i.1 < ν then
    (⟨0,Ordinal.omega0_pos.trans_le (omega_le_height nz)⟩,⟨i.1,h⟩)
  else
    (⟨1,Ordinal.one_lt_omega0.trans_le (omega_le_height nz)⟩,
      ⟨i.1-ν,(tail_lt (by simpa only [Ordinal.mul_succ] using (show i.1 < ω*Order.succ γ from i.2))).trans_le (omega_le_height nz)⟩)

private theorem split_old {γ : Ordinal.{u}} (nz : 0 < γ) (i : Index (Order.succ γ)) (hi : i.1 < ω*γ) :
    (split nz i).1.1 = 0 ∧ (split nz i).2.1 = i.1 := by classical simp [split,hi]

private theorem split_tail {γ : Ordinal.{u}} (nz : 0 < γ) (i : Index (Order.succ γ)) (hi : ω*γ ≤ i.1) :
    (split nz i).1.1 = 1 ∧ (split nz i).2.1 = i.1-ω*γ := by classical simp [split,not_lt_of_ge hi]

private theorem split_inj {γ : Ordinal.{u}} (nz : 0 < γ) : Injective (split nz) := by
  intro i j eq
  have e1 := congrArg (fun p : Index γ × Index γ => p.1.1) eq
  have e2 := congrArg (fun p : Index γ × Index γ => p.2.1) eq
  rcases lt_or_ge i.1 (ω*γ) with il | ih <;> rcases lt_or_ge j.1 (ω*γ) with jl | jh
  · exact Subtype.ext ((split_old nz i il).2.symm.trans (e2.trans (split_old nz j jl).2))
  · exact (zero_ne_one ((split_old nz i il).1.symm.trans (e1.trans (split_tail nz j jh).1))).elim
  · exact (one_ne_zero ((split_tail nz i ih).1.symm.trans (e1.trans (split_old nz j jl).1))).elim
  · apply Subtype.ext
    have e := (split_tail nz i ih).2.symm.trans (e2.trans (split_tail nz j jh).2)
    exact (Ordinal.add_sub_cancel_of_le ih).symm.trans ((congrArg (fun x => ω*γ+x) e).trans (Ordinal.add_sub_cancel_of_le jh))

private def rowTerm : Term (Fin 3) := (Term.var 0).image ((Term.var (some 2)).app ((Term.var (some 1)).orderedPair Term.bound))

private theorem mem_rowTerm (s a g z : ZFSet.{u}) : z ∈ rowTerm.eval ![s,a,g] ↔ ∃ x ∈ s, valueAt g (ZFSet.pair a x) = z := by
  simp only [rowTerm,Term.eval_image,ZFSet.mem_range,Term.eval_app,Term.eval_orderedPair]
  exact ⟨fun ⟨x,e⟩ => ⟨x.1,x.2,e⟩,fun ⟨x,h,e⟩ => ⟨⟨x,h⟩,e⟩⟩

private theorem split_range {γ : Ordinal.{u}} (nz : 0 < γ) (G : ZFSet.{u}) (gm : G ∈ level (Order.succ γ))
    (g : Index γ × Index γ → Index γ) (val : ∀ p, valueAt G (coords p) = ord (g p)) :
    ZFSet.range (fun i => ord (g (split nz i))) ∈ level (Order.succ γ) := by
  let α := Order.succ γ
  let ν := ω*γ
  have lt : ν < ω*α := Ordinal.mul_lt_mul_of_pos_left (Order.lt_succ γ) Ordinal.omega0_pos
  have hw : ω < ω*α := (omega_le_height nz).trans_lt lt
  have row (δ d : Ordinal.{u}) (hd : δ < ω*α) (h : d < ω*α) : rowTerm.eval ![ordinal δ,ordinal d,G] ∈ level α :=
    Closed.term (level_closed α) rowTerm _ (fun i => by fin_cases i; exacts [(ordinal_mem_level _ _).2 hd,(ordinal_mem_level _ _).2 h,gm])
  let a := rowTerm.eval ![ordinal ν,ordinal 0,G]
  let b := rowTerm.eval ![ordinal ω,ordinal 1,G]
  have mem : a ∪ b ∈ level α := Closed.binaryUnion (level_closed α) (a := a) (b := b) (row _ _ lt (Ordinal.omega0_pos.trans hw)) (row _ _ hw (Ordinal.one_lt_omega0.trans hw))
  suffices e : ZFSet.range (fun i => ord (g (split nz i))) = a ∪ b from e ▸ mem
  apply ZFSet.ext; intro z; rw [ZFSet.mem_range,ZFSet.mem_union]
  constructor
  · rintro ⟨i,rfl⟩
    rcases lt_or_ge i.1 ν with h | h
    · obtain ⟨e1,e2⟩ := split_old nz i h
      apply Or.inl; apply (mem_rowTerm _ _ _ _).2
      refine ⟨ordinal i.1,mem_ordinal.2 ⟨_,h,rfl⟩,?_⟩
      simpa only [coords,code,e1,e2] using val (split nz i)
    · obtain ⟨e1,e2⟩ := split_tail nz i h
      apply Or.inr; apply (mem_rowTerm _ _ _ _).2
      refine ⟨ordinal (i.1-ν),mem_ordinal.2 ⟨_,tail_lt (by simpa only [Ordinal.mul_succ] using (show i.1 < ω*Order.succ γ from i.2)),rfl⟩,?_⟩
      simpa only [coords,code,e1,e2] using val (split nz i)
  · rintro (h|h)
    · obtain ⟨x,hx,e⟩ := (mem_rowTerm _ _ _ _).1 h
      obtain ⟨i,hi,rfl⟩ := mem_ordinal.1 hx
      let j : Index α := ⟨i,hi.trans lt⟩
      obtain ⟨e1,e2⟩ := split_old nz j hi
      exact ⟨j,(val (split nz j)).symm.trans (by simpa only [coords,code,e1,e2] using e)⟩
    · obtain ⟨x,hx,e⟩ := (mem_rowTerm _ _ _ _).1 h
      obtain ⟨k,hk,rfl⟩ := mem_ordinal.1 hx
      let j : Index (Order.succ γ) := ⟨ν+k,by change ν+k < ω*Order.succ γ; rw [Ordinal.mul_succ]; exact add_lt_add_left hk ν⟩
      have hj : ν ≤ j.1 := by simpa only [add_zero] using add_le_add_left (Ordinal.zero_le k) ν
      obtain ⟨e1,e2⟩ := split_tail nz j hj
      have ek : j.1-ω*γ = k := Ordinal.add_sub_cancel _ _
      exact ⟨j,(val (split nz j)).symm.trans (by simpa only [coords,code,e1,e2,ek] using e)⟩

private theorem sigmaRow {α : Ordinal.{u}} (G z : (level α).toSet) :
    SigmaAt α (fun v : Fin 2 → (level α).toSet => (v 1).1 = valueAt G.1 (ZFSet.pair z.1 (v 0).1)) := by
  let I := Fin 2 ⊕ Fin 2
  let p : Fin 2 → (level α).toSet := ![G,z]
  let f : Term I := .var (Sum.inr 0)
  let t : Term I := .orderedPair (.var (Sum.inr 1)) (.var (Sum.inl 0))
  let h := simple_eq (simple_var (Sum.inl (1 : Fin 2) : I)) (f.app t).simple
  apply (SigmaAt.param p (SigmaDef.ofDelta (.pure h.choose))).congr
  intro v
  apply (h.choose_spec _).trans
  dsimp only; rw [Term.eval_app,Term.eval_orderedPair]; rfl

/-- In the successor case, use the two rows of the smaller pairing on ωγ
and on the final copy of ω. -/
def successorCompression {γ : Ordinal.{u}} (nz : 0 < γ) (E : Enumeration γ) :
    Compression (Order.succ γ) γ := by
  let α := Order.succ γ
  let ν := ω*γ
  have lt : ν < ω*α := Ordinal.mul_lt_mul_of_pos_left (Order.lt_succ γ) Ordinal.omega0_pos
  have hw : ω < ω*α := (omega_le_height nz).trans_lt lt
  choose g gi hg using E.inverse_mem
  let G := graph (coords (α := γ)) (fun p => ord (g p))
  have Gmem : G ∈ level α := hg
  have val (p : Index γ × Index γ) : valueAt G (coords p) = ord (g p) := valueAt_graph (coords_inj γ) p
  let d : (level α).toSet := ⟨ordinal ν,(ordinal_mem_level _ _).2 lt⟩
  let z : (level α).toSet := ⟨ordinal 0,(ordinal_mem_level _ _).2 (Ordinal.omega0_pos.trans hw)⟩
  let o : (level α).toSet := ⟨ordinal 1,(ordinal_mem_level _ _).2 (Ordinal.one_lt_omega0.trans hw)⟩
  let low := (SigmaAt.param (fun _ : Unit => d)
    (SigmaDef.ofDelta (PredicateDelta.pure (Delta.mem (Sum.inl (0 : Fin 2)) (Sum.inr ()))))).conj (sigmaRow ⟨G,Gmem⟩ z)
  let tail := (((finite_addition (ν := ν) (Ordinal.mul_succ ω γ) hw).map ![some (0 : Fin 2),none]).conj
    ((sigmaRow ⟨G,Gmem⟩ o).map ![none,some (1 : Fin 2)])).ex
  refine ⟨g ∘ split nz,gi.comp (split_inj nz),(low.disj tail).congr (fun v => ?_),split_range nz G Gmem g val⟩
  constructor
  · rintro (⟨h,ev⟩|⟨a,⟨n,ex,en⟩,ev⟩)
    · obtain ⟨ξ,hξ,eξ⟩ := mem_ordinal.1 (show (v 0).1 ∈ ordinal ν from h)
      let i : Index α := ⟨ξ,hξ.trans lt⟩
      obtain ⟨e1,e2⟩ := split_old nz i hξ
      refine ⟨i,eξ.symm,?_⟩
      change (v 1).1 = valueAt G (ZFSet.pair (ordinal 0) (v 0).1) at ev
      rw [← eξ] at ev
      exact ev.trans (by simpa only [coords,code,e1,e2] using val (split nz i))
    · change (v 0).1 = ordinal (ν+n) at ex
      change a.1 = ordinal (n : Ordinal.{u}) at en
      change (v 1).1 = valueAt G (ZFSet.pair (ordinal 1) a.1) at ev
      rw [en] at ev
      let i : Index α := ⟨ν+n,by change ν+n < ω*Order.succ γ; rw [Ordinal.mul_succ]; exact add_lt_add_left (Ordinal.nat_lt_omega0 n) ν⟩
      have hi : ν ≤ i.1 := by simpa only [add_zero] using add_le_add_left (Ordinal.zero_le (n : Ordinal.{u})) ν
      obtain ⟨e1,e2⟩ := split_tail nz i hi
      have ek : i.1-ω*γ = n := Ordinal.add_sub_cancel _ _
      exact ⟨i,ex,ev.trans (by simpa only [coords,code,e1,e2,ek] using val (split nz i))⟩
  · rintro ⟨i,ex,ev⟩
    rcases lt_or_ge i.1 ν with hi | hi
    · obtain ⟨e1,e2⟩ := split_old nz i hi
      apply Or.inl
      refine ⟨?_,?_⟩
      · change (v 0).1 ∈ ordinal ν; rw [ex]; exact mem_ordinal.2 ⟨i.1,hi,rfl⟩
      · change (v 1).1 = valueAt G (ZFSet.pair (ordinal 0) (v 0).1)
        rw [ex]; exact ev.trans (by simpa only [coords,code,e1,e2,ord] using (val (split nz i)).symm)
    · obtain ⟨e1,e2⟩ := split_tail nz i hi
      have hk : i.1-ν < ω := tail_lt (by simpa only [Ordinal.mul_succ] using (show i.1 < ω*Order.succ γ from i.2))
      obtain ⟨n,en⟩ := Ordinal.lt_omega0.1 hk
      let a : (level α).toSet := ⟨ordinal (n : Ordinal.{u}),(ordinal_mem_level _ _).2 ((Ordinal.nat_lt_omega0 n).trans hw)⟩
      have ei : ν+n = i.1 := en ▸ Ordinal.add_sub_cancel_of_le hi
      refine Or.inr ⟨a,⟨n,ex.trans (congrArg ordinal ei.symm),rfl⟩,?_⟩
      have en' : i.1-ω*γ = n := en
      change (v 1).1 = valueAt G (ZFSet.pair (ordinal 1) (ordinal (n : Ordinal.{u})))
      exact ev.trans (by simpa only [coords,code,e1,e2,en'] using (val (split nz i)).symm)

/-- Jensen's Lemma 2.10.1 for all ordinals α. -/
def enumeration (α : Ordinal.{u}) : Enumeration α := by
  induction α using Ordinal.limitRecOn with
  | H₁ => exact Enumeration.ofClosed _ (fun _ h => False.elim ((Ordinal.not_lt_zero _) (by simpa only [mul_zero] using h)))
  | H₂ γ ih =>
    by_cases nz : 0 < γ
    · exact (successorCompression nz ih).enumeration (Order.lt_succ γ) ih
    · have e : γ = 0 := le_antisymm (le_of_not_gt nz) (Ordinal.zero_le _)
      subst γ
      apply Enumeration.ofClosed
      simpa only [Order.succ_eq_add_one,zero_add,mul_one,Cardinal.ord_aleph0] using closed_cardinal.{u} Cardinal.aleph0 le_rfl
  | H₃ α lim ih => exact limitEnumeration lim ih

end
end Square.Jensen.OrdinalPairs
