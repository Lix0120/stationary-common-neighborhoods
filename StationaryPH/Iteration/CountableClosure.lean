import StationaryPH.Iteration.LiftingDiagram

namespace Threading
open Set Cardinal
universe u v
variable {K : Type u} [LinearOrder K] {A : Type v} [AddCommGroup A]

/-- Lift a descending ω-sequence in R to the equal-height pairs. -/
theorem Approx.countably_closed {κ : Cardinal.{u}} (hr : κ.IsRegular) (hu : ℵ₀ < κ)
    (f : ℕ → Approx κ.ord.toType A) (anti : Antitone f) : ∃ p, ∀ n, p ≤ f n := by
  let D (n : ℕ) := {p : Paired κ.ord.toType A // p.condition = f n}
  obtain ⟨p,hp⟩ := Paired.projection_onto (f 0)
  have step (n : ℕ) (q : D n) : ∃ r : D (n+1), r.1 ≤ q.1 := by
    obtain ⟨r,hr,he⟩ := q.1.projection_lift (f (n+1)) (by rw [q.2]; exact anti (Nat.le_succ n))
    exact ⟨⟨r,he⟩,hr⟩
  let g (n : ℕ) : D n := Nat.rec (motive := D) ⟨p,hp⟩ (fun i q => (step i q).choose) n
  have ag : Antitone (fun n => (g n).1) := antitone_nat_of_succ_le (fun n => (step n (g n)).choose_spec)
  let a (n : ULift.{u} ℕ) := (f n.down).height
  obtain ⟨η,hη⟩ := Extraction.exists_strict_bound hr (show #(range a) < κ from mk_range_le.trans_lt (by simpa using hu))
  obtain ⟨q,_,hq⟩ := Paired.lower_at (fun n => (g n).1) ag η (fun n => (g n).2 ▸ (hη _ ⟨⟨n⟩,rfl⟩).le)
  exact ⟨q.condition,fun n => (g n).2 ▸ (hq n).condition⟩

end Threading

namespace Forcing.SetFormula
open Set Cardinal FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {M N : Set ZFSet.{u}} {α : Type}

/-- The value at m is a subset of the value at n. -/
private def evalLE (g m n : α) : Fml α :=
  allSets fun i z => (memEval z (i g) (i m)).imp (memEval z (i g) (i n))

private theorem evalLE_iff (W : ZFCMinus M) (ρ : α → M) (g m n : α) :
    (evalLE g m n).Realize ρ ↔ valueAt (ρ g).1 (ρ m).1 ⊆ valueAt (ρ g).1 (ρ n).1 := by
  simp only [evalLE,realize_allSets,Language.Formula.realize_imp,realize_memEval W.transitive,extend,Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun h _ hz => h ⟨_,W.transitive (valueAt_mem_model W.separationReplacement (ρ g).2 (ρ m).2) hz⟩ hz,fun h _ hz => h hz⟩

private def evalLower (g m q : α) : Fml α :=
  allSets fun i z => (memEval z (i g) (i m)).imp (isMem z (i q))

private theorem evalLower_iff (W : ZFCMinus M) (ρ : α → M) (g m q : α) :
    (evalLower g m q).Realize ρ ↔ valueAt (ρ g).1 (ρ m).1 ⊆ (ρ q).1 := by
  simp only [evalLower,realize_allSets,Language.Formula.realize_imp,realize_memEval W.transitive,realize_isMem,extend,Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun h _ hz => h ⟨_,W.transitive (valueAt_mem_model W.separationReplacement (ρ g).2 (ρ m).2) hz⟩ hz,fun h _ hz => h hz⟩

/-- The formula for countable closure of a carrier ordered by reverse inclusion. -/
def omegaClosedF (ω d : α) : Fml α :=
  allSets fun i g =>
    ((allIn (i ω) fun j n => exIn (j (i d)) fun k y => isValue y (k (j g)) (k n)) ⊓
    allIn (i ω) fun j n => allIn n fun k m => evalLE (k (j g)) m (k n)).imp
    (exIn (i d) fun j q => allIn (j (i ω)) fun k n => evalLower (k (j g)) n (k q))

private theorem nat_mem_nat {n m : ℕ} : natCode.{u} n ∈ natCode m ↔ n < m := by
  rw [mem_natCode_iff]
  exact ⟨fun ⟨k,h⟩ => Coding.natCode_injective h ▸ k.2,fun h => ⟨⟨n,h⟩,rfl⟩⟩

theorem omegaClosedF_iff (W : ZFCMinus M) (ρ : α → M) (ω d : α) (hω : (ρ ω).1 = ZFSet.omega) :
    (omegaClosedF ω d).Realize ρ ↔ ∀ g : M, (∀ n : ℕ, valueAt g.1 (natCode n) ∈ (ρ d).1) →
      (∀ n m : ℕ, m < n → valueAt g.1 (natCode m) ⊆ valueAt g.1 (natCode n)) →
      ∃ q ∈ (ρ d).1, ∀ n : ℕ, valueAt g.1 (natCode n) ⊆ q := by
  simp only [omegaClosedF,realize_allSets,Language.Formula.realize_imp,Language.Formula.realize_inf,
    realize_allIn W.transitive,realize_exIn W.transitive,realize_isValue W.transitive,evalLE_iff W,evalLower_iff W,
    extend,Sum.elim_inl,Sum.elim_inr,hω,← range_natCode_omega,forall_exists_index,forall_apply_eq_imp_iff,
    exists_prop,exists_eq_right_right,and_imp]
  have mem (n : ℕ) : natCode.{u} n ∈ ZFSet.range natCode.{u} := ZFSet.mem_range.2 ⟨n,rfl⟩
  constructor
  · intro h g ht hd
    obtain ⟨q,hq,hb⟩ := h g (fun z hz => by
      obtain ⟨n,rfl⟩ := ZFSet.mem_range.1 hz
      exact ⟨_,ht n,rfl⟩) (fun z hz y hy => by
        obtain ⟨n,rfl⟩ := ZFSet.mem_range.1 hz
        obtain ⟨m,rfl⟩ := (mem_natCode_iff n y).1 hy
        exact hd n m.1 m.2)
    exact ⟨q,hq,fun n => hb _ (mem n)⟩
  · intro h g ht hd
    obtain ⟨q,hq,hb⟩ := h g (fun n => by obtain ⟨y,hy,rfl⟩ := ht _ (mem n); exact hy)
      (fun n m hmn => hd _ (mem n) _ (nat_mem_nat.2 hmn))
    exact ⟨q,hq,fun z hz => by obtain ⟨n,rfl⟩ := ZFSet.mem_range.1 hz; exact hb n⟩

end
end Forcing.SetFormula
