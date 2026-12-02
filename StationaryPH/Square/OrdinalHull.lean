import StationaryPH.Square.PairDefinitions

namespace Square.Jensen.Skolem
open Set Function
open Constructible (ordinal ordinal_isOrdinal ordinal_rank_eq)
open OrdinalPairs (point code ClosedAt)
open scoped Ordinal
universe u
noncomputable section

def ordinals (α : Ordinal.{u}) : Set ZFSet.{u} := {x | x ∈ level α ∧ x.IsOrdinal}

private theorem ordinal_image_pairs {α : Ordinal.{u}} (closed : ClosedAt (ω*α)) :
    ∀ x ∈ image ∅ α (ordinals α), ∀ y ∈ image ∅ α (ordinals α), ZFSet.pair x y ∈ image ∅ α (ordinals α) := by
  rintro _ ⟨i,s,x,hs,hi,rfl⟩ _ ⟨j,t,y,ht,hj,rfl⟩
  let F := Fin 2 ⊕ Fin 5
  let a : Fin 2 → F := Sum.inl
  let b : Fin 5 → F := Sum.inr
  let R := (SigmaDef.ordinalPair.{u} (a 1) (b 4)).conj ((SigmaDef.pair (b 4) (b 0) (b 1)).conj
    ((SigmaDef.graph i (b 0) (b 2)).conj
    ((SigmaDef.graph j (b 1) (b 3)).conj (SigmaDef.pair (a 0) (b 2) (b 3)))))
  obtain ⟨k,hk⟩ := R.exTuple.witness
  let pair (v w : (level α).toSet) : (level α).toSet := ⟨ZFSet.pair v.1 w.1,Closed.pairCode (level_closed α) v.2 w.2⟩
  have deg (v : (level α).toSet) (h : v.1.IsOrdinal) : v.1.rank < ω*α := (ordinal_mem_level _ _).1 (by rw [ordinal_rank_eq h]; exact v.2)
  obtain ⟨ξ,hξ,eq⟩ := closed (s.1.rank,t.1.rank) (max_lt (deg s hs.2) (deg t ht.2))
  let v : (level α).toSet := ⟨ordinal ξ,(ordinal_mem_level _ _).2 hξ⟩
  have cv : code (point v.1.rank) = ZFSet.pair s.1 t.1 := by
    change code (point (ordinal ξ).rank) = _
    rw [Constructible.rank_ordinal,eq,code,ordinal_rank_eq hs.2,ordinal_rank_eq ht.2]
  obtain ⟨z,hz,f,⟨_,ev⟩,ep,h1,h2,hz'⟩ := hk α ∅ (amenable_empty _) v
    ⟨pair x y,![s,t,x,y,pair s t],⟨ordinal_isOrdinal _,cv.symm⟩,rfl,hi,hj,rfl⟩
  change (f 4).1 = code (point v.1.rank) at ev
  change (f 4).1 = ZFSet.pair (f 0).1 (f 1).1 at ep
  change value ∅ α i (f 0) = some (f 2) at h1
  change value ∅ α j (f 1) = some (f 3) at h2
  change z.1 = ZFSet.pair (f 2).1 (f 3).1 at hz'
  obtain ⟨e1,e2⟩ := ZFSet.pair_inj.1 ((ev.trans cv).symm.trans ep)
  rw [← (Subtype.ext e1 : s = f 0)] at h1
  rw [← (Subtype.ext e2 : t = f 1)] at h2
  rw [Option.some.inj (h1.symm.trans hi),Option.some.inj (h2.symm.trans hj)] at hz'
  exact ⟨k,v,z,⟨v.2,ordinal_isOrdinal _⟩,hz,hz'⟩

theorem WitnessClosed.rud {A S : Set ZFSet.{u}} {α : Ordinal.{u}} (hc : WitnessClosed A S α)
    (sub : S ⊆ (level α).toSet) : Closed S := by
  intro n f v hv
  let h := simple_eq (simple_var (none : Option (Fin n))) (f.simple.map some)
  let φ := PredicateDelta.pure h.choose
  let w (i) : S := ⟨v i,hv i⟩
  have hα : f.eval v ∈ level α := level_closed _ f v (fun i => sub (hv i))
  have eq (z : ZFSet.{u}) : φ.eval A (env v z) ↔ z = f.eval v := h.choose_spec _
  obtain ⟨m,hm⟩ := hc φ w ⟨⟨f.eval v,hα⟩,(eq _).2 rfl⟩
  exact (eq m.1).1 hm ▸ m.2

/-- At a level closed under Gödel pairing, the Σ₁ Skolem image of the
ordinals is the entire J-level. -/
theorem image_ordinals {α : Ordinal.{u}} (closed : ClosedAt (ω*α)) :
    image ∅ α (ordinals α) = (level α).toSet := by
  apply Set.Subset.antisymm (image_subset _ _ _)
  intro x hx
  have αpos : 0 < α := lt_of_le_of_ne (Ordinal.zero_le _) (fun he => ZFSet.not_mem_empty x (level_zero ▸ he ▸ hx))
  have pos : 0 < ω*α := by simpa only [mul_zero] using Ordinal.mul_lt_mul_of_pos_left αpos Ordinal.omega0_pos
  have ne0 : (ordinals α).Nonempty := ⟨ordinal 0,(ordinal_mem_level _ _).2 pos,ordinal_isOrdinal _⟩
  let X := image (∅ : Set ZFSet.{u}) α (ordinals α)
  have sub : ordinals α ⊆ (level α).toSet := fun _ h => h.1
  have hc : WitnessClosed ∅ X α := witnessClosed (amenable_empty _) (image_subset _ _ _)
    (ne0.mono (subset_image (amenable_empty _) sub)) (ordinal_image_pairs closed) (image_closed (amenable_empty _))
  have rud := @WitnessClosed.rud _ _ _ hc (image_subset _ _ _)
  have auxX (ξ : Ordinal.{u}) (lt : ξ < ω*α) : aux ξ ∈ X := by
    obtain ⟨j,hj⟩ := (SigmaDef.auxLevel.{u} (1 : Fin 2) 0).witness
    let q : (level α).toSet := ⟨ordinal ξ,(ordinal_mem_level _ _).2 lt⟩
    let y : (level α).toSet := ⟨aux ξ,auxHistory.state_mem lt⟩
    have eq : q.1.rank = ξ := Constructible.rank_ordinal _
    obtain ⟨b,hb,_,eb⟩ := hj α ∅ (amenable_empty _) q ⟨y,ordinal_isOrdinal _,congrArg aux eq.symm⟩
    exact ⟨j,q,b,⟨q.2,ordinal_isOrdinal _⟩,hb,eb.trans (congrArg aux eq)⟩
  obtain ⟨t,et⟩ := (Expression.mem_level_iff α x).1 hx
  rw [← et]
  clear et
  induction t with
  | leaf β =>
    change level β.1 ∈ X
    exact aux_omega_mul β.1 ▸ auxX (ω*β.1) (Ordinal.mul_lt_mul_of_pos_left β.2 Ordinal.omega0_pos)
  | node k _ _ _ h1 h2 h3 => exact Basis.of_closed rud k h1 h2 h3

end
end Square.Jensen.Skolem
