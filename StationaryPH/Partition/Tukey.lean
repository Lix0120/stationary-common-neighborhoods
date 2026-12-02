import StationaryPH.Partition.Extension
import StationaryPH.Partition.Finite
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Order.Fin.Basic

namespace Partition

universe u v w

variable {P : Type u} {Q : Type v} {C : Type w} [Preorder P] [Preorder Q]

omit [Preorder P] in
private theorem exists_flag_of_cofinal [Nonempty Q] {n : ℕ} (g : P → Q) (r : Q → P)
    (F : Tuple Q (n + 1) → Q) (hF : Cofinal F) :
    ∃ f : Flag Q (n + 1), ∀ j : Fin n, g (r (F (f.face j.castSucc))) ≤ F (f.face j.succ) := by
  classical
  -- t₁ = (q₀), tⱼ₊₁ = tⱼ ⌢ (g(r(F(tⱼ)))).
  let T : (i : Fin (n + 1)) → {s : Tuple Q (n + 1) // s.val.length = i.val + 1} :=
    Fin.induction ⟨singleton Classical.ofNonempty, rfl⟩ fun i s =>
      ⟨⟨s.1.val ++ [g (r (F s.1))], by simp, by
          rw [List.length_append, s.2]
          exact Nat.succ_le_succ i.isLt⟩, by simp [s.2]⟩
  have step (i : Fin n) :
      (T i.succ).1.val = (T i.castSucc).1.val ++ [g (r (F (T i.castSucc).1))] := rfl
  letI : IsTrans (List Q) List.Sublist := ⟨fun _ _ _ => List.Sublist.trans⟩
  have sub (i j : Fin (n + 1)) (hij : i ≤ j) : (T i).1.val.Sublist (T j).1.val := by
    rcases hij.lt_or_eq with hij | rfl
    · refine (Fin.liftFun_iff_succ (f := fun k => (T k).1.val) List.Sublist).2 ?_ hij
      intro k
      rw [step]
      exact List.sublist_append_left _ _
    · exact List.Sublist.refl _
  refine ⟨⟨fun i => (T i).1, fun i => (T i).2, sub⟩, ?_⟩
  intro i
  apply (hF.1 _).trans
  apply hF.2
  change [g (r (F (T i.castSucc).1))].Sublist (T i.succ).1.val
  simp [step]

private theorem ph_tukey_infinite [Nonempty Q] [Infinite C] {n : ℕ}
    (hg : TukeyLE P Q) (hQ : PH Q n C) : PH P n C := by
  classical
  obtain ⟨g, hg⟩ := hg
  choose r hr using hg
  obtain ⟨e⟩ : Nonempty (C ≃ C × Bool) := by
    erw [← Cardinal.eq, Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_bool,
      Cardinal.lift_natCast, mul_two, Cardinal.add_eq_self (Cardinal.aleph0_le_mk C)]
  intro c
  let d (q : Fin (n + 1) → Q) : C × Bool :=
    (c (fun j => r (q j)), decide (∀ j : Fin n, g (r (q j.castSucc)) ≤ q j.succ))
  obtain ⟨F, hF, k, hk⟩ := hQ (fun q => e.symm (d q))
  have hd (f : Flag Q (n + 1)) : d (fun j => F (f.face j)) = e k := by
    simpa using congrArg e (hk f)
  -- For the flag (tⱼ), the second color coordinate is 1.
  obtain ⟨f₀, h₀⟩ := exists_flag_of_cofinal g r F hF
  have hk₂ : (e k).2 = true := by
    rw [← hd f₀]
    exact decide_eq_true h₀
  have hmono (f : Flag Q (n + 1)) : Monotone (fun j => r (F (f.face j))) := by
    have hb : ∀ j : Fin n, g (r (F (f.face j.castSucc))) ≤ F (f.face j.succ) :=
      of_decide_eq_true ((congrArg Prod.snd (hd f)).trans hk₂)
    exact Fin.monotone_iff_le_succ.2 fun j => hr _ _ (hb j)
  refine ⟨fun s => r (F (s.map g)), ⟨fun p => hr _ _ (hF.1 (g p)), ?_⟩, (e k).1, ?_⟩
  · intro s t hst
    obtain ⟨f, i, j, hij, hi, hj⟩ :=
      Flag.exists_of_sublist (s.map g) (t.map g) (hst.map g)
    simpa only [hi, hj] using hmono f hij
  · intro f
    exact congrArg Prod.fst (hd (f.map g))

/-- Theorem 6.4. The partition hypothesis is downward closed in the Tukey order. -/
theorem ph_of_tukey [Nonempty P] [IsDirected P (· ≤ ·)] [Nonempty Q] [IsDirected Q (· ≤ ·)]
    {n : ℕ} (hg : TukeyLE P Q) (hQ : PH Q n C) : PH P n C := by
  cases finite_or_infinite C with
  | inl h => exact ph_finite n
  | inr h => exact ph_tukey_infinite hg hQ

end Partition
