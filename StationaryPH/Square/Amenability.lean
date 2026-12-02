import StationaryPH.Square.BoundedSurjection

namespace Square.Jensen
open Set Function
universe u
noncomputable section
namespace PredicateDelta

/-- The empty set as the interpretation of the extra predicate in the pure language. -/
def erase {ι : Type} : PredicateDelta ι → Delta ι
  | .pure φ => φ
  | .atom i => .mem i i
  | .neg φ => .neg φ.erase
  | .conj φ ψ => .conj φ.erase ψ.erase
  | .all i φ => .all i φ.erase

theorem eval_erase {ι : Type} (φ : PredicateDelta ι) (v : ι → ZFSet.{u}) :
    φ.erase.eval v ↔ φ.eval ∅ v := by
  induction φ with
  | pure => rfl
  | atom i => exact ⟨fun h => (ZFSet.mem_irrefl _ h).elim,False.elim⟩
  | neg _ ih => exact not_congr (ih _)
  | conj _ _ ih jh => exact and_congr (ih _) (jh _)
  | all _ _ ih => exact forall_congr' fun _ => forall_congr' fun _ => ih _

end PredicateDelta
namespace Projection

private theorem separation {n : ℕ} {α β : Ordinal.{u}} (lt : β < α) (d : (level α).toSet)
    (p : Fin n → (level α).toSet) {P : SigmaDef.Pred.{u} (Option (Fin n))}
    (φ : PredicateDelta (Option (Option (Fin n))))
    (h : ∀ x : (level α).toSet, x.1 ∈ d.1 → (P α ∅ (add p x) ↔ ∃ t : (level β).toSet,
      φ.eval (∅ : Set ZFSet.{u}) (env (fun i => (add p x i).1) t.1))) :
    d.1.sep (· ∈ {z | ∃ x : (level α).toSet, x.1 = z ∧ P α ∅ (add p x)}) ∈ level α := by
  let W := Option (Option (Fin n))
  let v : W → ZFSet.{u} := env (env (fun i => (p i).1) (level β)) d.1
  let f : Option (Option (Fin n)) → Option (Option W) := Option.map (Option.map (fun j => some (some j)))
  let ψ := PredicateDelta.ex (some (some (none : Option (Fin n)))) (φ.map f)
  let a : Term W := .var none
  let t := a.separate ψ.erase
  have hv (i : W) : v i ∈ level α := by
    rcases i with _|(_|k); exacts [d.2,level_mem_level lt,(p k).2]
  let e := Fintype.equivFin W
  have ht := Closed.term (level_closed α) (t.map e) (v ∘ e.symm) (fun i => hv (e.symm i))
  rw [Term.eval_map,Function.comp_assoc,e.symm_comp_self,Function.comp_id] at ht
  suffices e : d.1.sep (· ∈ {z | ∃ x : (level α).toSet, x.1 = z ∧ P α ∅ (add p x)}) = t.eval v from e ▸ ht
  apply ZFSet.ext; intro z
  rw [ZFSet.mem_sep,Term.mem_separate,PredicateDelta.eval_erase,PredicateDelta.eval_ex]
  change (z ∈ d.1 ∧ _) ↔ z ∈ d.1 ∧ ∃ b ∈ level β, _
  apply and_congr_right; intro hz
  let x : (level α).toSet := ⟨z,level_transitive _ _ d.2 hz⟩
  have sem (b : ZFSet.{u}) : (φ.map f).eval ∅ (env (env v z) b) ↔
      φ.eval ∅ (env (fun i => (add p x i).1) b) := by
    rw [PredicateDelta.eval_map]
    have e : env (env v z) b ∘ f = env (fun i => (add p x i).1) b := by
      funext j; rcases j with _|(_|i) <;> rfl
    rw [e]
  constructor
  · rintro ⟨y,ey,hy⟩
    have e : y = x := Subtype.ext ey
    obtain ⟨b,hb⟩ := (h x hz).1 (e ▸ hy)
    exact ⟨b.1,b.2,(sem _).2 hb⟩
  · rintro ⟨b,hb,hy⟩
    exact ⟨x,rfl,(h x hz).2 ⟨⟨b,hb⟩,(sem _).1 hy⟩⟩

/-- Jensen, Lemma 2.13, for limit levels and domains contained in members of
Jα. A Σ₁ partial surjection from a bounded domain exists precisely when a
Σ₁ subset of Jα fails amenability. -/
theorem allAmenable_iff_no_bounded_surjection {α : Ordinal.{u}} (lim : Order.IsSuccLimit α) :
    AllAmenable α ↔ ¬ BoundedSurjection α := by
  refine ⟨AllAmenable.no_bounded_surjection,?_⟩
  intro no n P defP p d hd
  let v := add p (⟨d,hd⟩ : (level α).toSet)
  have earlier (i : Option (Fin n)) : ∃ β < α, (v i).1 ∈ level β := by
    obtain ⟨δ,hδ,h⟩ := mem_level.1 (v i).2
    exact ⟨Order.succ δ,lim.succ_lt hδ,level_succ δ ▸ h⟩
  choose f hf hm using earlier
  let γ := Finset.univ.sup f
  have lt : γ < α := (Finset.sup_lt_iff (bot_le.trans_lt (hf none))).2 fun i _ => hf i
  have hv (i) : (v i).1 ∈ level γ := level_mono (Finset.le_sup (f := f) (Finset.mem_univ i)) (hm i)
  let S := (level γ).toSet
  have sub : S ⊆ (level α).toSet := level_mono lt.le
  have ne : S.Nonempty := ⟨d,hv none⟩
  have tr : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ S → y ∈ x → y ∈ S := fun {_ _} hx hy => level_transitive _ _ hx hy
  have pairs : ∀ x ∈ S, ∀ y ∈ S, ZFSet.pair x y ∈ S := fun _ hx _ hy => Closed.pairCode (level_closed _) hx hy
  obtain ⟨β,le,eq⟩ := Skolem.image_eq_level sub ne tr pairs
  have βlt : β < α := lt_of_le_of_ne le (fun e => no (of_image_eq lt (e ▸ eq)))
  have hc : Skolem.WitnessClosed ∅ (Skolem.image ∅ α S) α := Skolem.image_witnessClosed (Skolem.amenable_empty _) sub ne pairs
  have incl : S ⊆ Skolem.image ∅ α S := Skolem.subset_image (Skolem.amenable_empty _) sub
  obtain ⟨φ,hφ⟩ := defP
  apply separation βlt ⟨d,hd⟩ p φ
  intro x hx
  let w (i : Option (Fin n)) : Skolem.image ∅ α S :=
    i.elim ⟨x.1,incl (tr (hv none) hx)⟩ (fun k => ⟨(p k).1,incl (hv (some k))⟩)
  have ew : (fun i => (w i).1) = (fun i => (add p x i).1) := by funext i; cases i <;> rfl
  rw [← hφ α ∅ ⟨d,hd⟩ (add p x)]
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨z,hz⟩ := hc φ w ⟨t,ew ▸ ht⟩
    exact ⟨⟨z.1,eq ▸ z.2⟩,ew ▸ hz⟩
  · rintro ⟨t,ht⟩
    exact ⟨⟨t.1,level_mono le t.2⟩,ht⟩

end Projection
end
end Square.Jensen
