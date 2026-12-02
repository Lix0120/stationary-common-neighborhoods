import StationaryPH.Square.Constructible
import Mathlib.Data.Fintype.Order

namespace Square.Constructible
open FirstOrder Forcing Forcing.SetFormula Set
universe u
noncomputable section

/-- Inclusion of L_α in L as a membership structure. -/
def incl (α : Ordinal.{u}) : (level α).toSet ↪[setLanguage] universeL.{u} where
  toFun := fun x => ⟨x.1,α,x.2⟩
  inj' := fun _ _ h => Subtype.ext (congrArg (fun t : universeL.{u} => t.1) h)
  map_fun' := fun {_} f => nomatch f
  map_rel' := fun {_} R => by cases R; intro s; rfl

private abbrev WitnessIndex (α : Ordinal.{u}) := Σ n : ℕ,
  setLanguage.BoundedFormula Empty (n+1) × (Fin n → (level α).toSet)

open Classical in
private def witness {α : Ordinal.{u}} (e : WitnessIndex α) : universeL.{u} :=
  if h : ∃ z : universeL, e.2.1.Realize default (Fin.snoc (incl α ∘ e.2.2) z) then h.choose
  else ⟨_,ordinal_mem_universeL 0⟩

private theorem witness_spec {α : Ordinal.{u}} (e : WitnessIndex α) (z : universeL.{u})
    (hz : e.2.1.Realize default (Fin.snoc (incl α ∘ e.2.2) z)) :
    e.2.1.Realize default (Fin.snoc (incl α ∘ e.2.2) (witness e)) := by
  classical
  have h : ∃ t : universeL, e.2.1.Realize default (Fin.snoc (incl α ∘ e.2.2) t) := ⟨z,hz⟩
  rw [witness,dif_pos h]
  exact h.choose_spec

private def next (α : Ordinal.{u}) :=
  max (Order.succ α) (⨆ e : WitnessIndex α, (witness e).2.choose)

private theorem witness_mem {α : Ordinal.{u}} (e : WitnessIndex α) : (witness e).1 ∈ level (next α) := by
  apply level_mono ((Ordinal.le_iSup (fun e : WitnessIndex α => (witness e).2.choose) e).trans (le_max_right _ _))
  exact (witness e).2.choose_spec

/-- In the ambient universe, arbitrarily high levels L_δ are elementary in L. -/
theorem elementary_levels (α : Ordinal.{u}) : ∃ δ > α, ∃ j : (level δ).toSet ↪ₑ[setLanguage] universeL.{u},
    ∀ x, (j x).1 = x.1 := by
  classical
  let s : ℕ → Ordinal.{u} := Nat.rec α (fun _ a => next a)
  have inc (n) : s n < s (n+1) := (Order.lt_succ _).trans_le (le_max_left _ _)
  have mono := strictMono_nat_of_lt_succ inc
  let δ := ⨆ n, s n
  have bound (n) : s n ≤ δ := Ordinal.le_iSup s n
  have covered {x : ZFSet.{u}} (h : x ∈ level δ) : ∃ n, x ∈ level (s n) := by
    obtain ⟨β,hβ,hx⟩ := mem_level.1 h
    obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.1 hβ
    exact ⟨n,mem_level.2 ⟨β,hn,hx⟩⟩
  refine ⟨δ,(inc 0).trans_le (bound 1),(incl δ).toElementaryEmbedding ?_,fun _ => rfl⟩
  intro n φ x z hz
  choose j hj using fun i => covered (x i).2
  let m := Finset.univ.sup j
  let y (i : Fin n) : (level (s m)).toSet := ⟨(x i).1,level_mono (mono.monotone (Finset.le_sup (f := j) (Finset.mem_univ i))) (hj i)⟩
  let e : WitnessIndex (s m) := ⟨n,φ,y⟩
  have eq : incl (s m) ∘ y = incl δ ∘ x := rfl
  have spec : φ.Realize default (Fin.snoc (incl δ ∘ x) (witness e)) := by
    have h := witness_spec e z (show φ.Realize default (Fin.snoc (incl (s m) ∘ y) z) from eq.symm ▸ hz)
    exact h
  let t : (level δ).toSet := ⟨(witness e).1,level_mono (bound (m+1)) (witness_mem e)⟩
  exact ⟨t,spec⟩

end
end Square.Constructible
