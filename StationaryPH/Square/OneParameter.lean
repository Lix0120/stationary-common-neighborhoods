import StationaryPH.Square.SuccessorPairs

namespace Square.Jensen
open Set Function
open Projection (add)
universe u
noncomputable section
namespace SigmaAt

/-- A finite tuple of parameters in Jα can be replaced by one material parameter. -/
theorem oneParameter {ι : Type} {α : Ordinal.{u}} {R : (ι → (level α).toSet) → Prop}
    (h : SigmaAt α R) (ne : (level α).toSet.Nonempty) :
    ∃ (p : (level α).toSet) (F : SigmaDef.Pred.{u} (Option ι)), SigmaDef F ∧
      ∀ v, F α ∅ (add v p) ↔ R v := by
  obtain ⟨σ,fs,q,A,⟨φ,hφ⟩,e⟩ := h
  let n := Fintype.card σ
  let equiv := Fintype.equivFin σ
  let s (i : Fin n) := (q (equiv.symm i)).1
  obtain ⟨d,hd⟩ := ne
  let k := Skolem.pack d s
  have pack_mem {m} (f : Fin m → ZFSet.{u}) (hf : ∀ i, f i ∈ level α) : Skolem.pack d f ∈ level α := by
    induction m with
    | zero => exact hd
    | succ m ih => exact Closed.pairCode (level_closed _) (hf 0) (ih _ (fun i => hf i.succ))
  let p : (level α).toSet := ⟨k,pack_mem s (fun _ => (q _).2)⟩
  let V := Option (Option ι)
  let m : Option (ι ⊕ σ) → V ⊕ Fin n := fun j => j.elim (Sum.inl none)
    (Sum.elim (fun a => Sum.inl (some (some a))) (fun b => Sum.inr (equiv b)))
  let ψ := Skolem.unpack.{u} n (some (none : Option ι)) (φ.map m)
  let F : SigmaDef.Pred.{u} (Option ι) := fun β B v => ∃ z : (level β).toSet, ψ.eval B (env (fun i => (v i).1) z.1)
  refine ⟨p,F,⟨ψ,fun _ _ _ _ => Iff.rfl⟩,fun v => ?_⟩
  apply Iff.trans _ ((hφ α ∅ ⟨d,hd⟩ (Sum.elim v q)).trans (e v))
  apply exists_congr; intro z
  let w := env (fun i => (add v p i).1) z.1
  apply (Skolem.eval_unpack ∅ n _ _ w s d rfl).trans
  rw [PredicateDelta.eval_map]
  have eq : Sum.elim w s ∘ m = env (fun i => ((Sum.elim v q) i).1) z.1 := by
    funext j; rcases j with _| (i|i)
    · rfl
    · rfl
    · exact congrArg (fun k => (q k).1) (equiv.symm_apply_apply i)
  rw [eq]

end SigmaAt
end
end Square.Jensen
