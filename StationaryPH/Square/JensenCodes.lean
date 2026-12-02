import StationaryPH.Square.JensenCondensation
import StationaryPH.Levy.Size

namespace Square.Jensen
open Set Cardinal
open scoped Ordinal
universe u v w
noncomputable section

/-- Terms in the finite basis of rudimentary operations. -/
inductive Expression (σ : Type v) : Type v
  | leaf (i : σ)
  | node (k : Basis) (a b c : Expression σ)

namespace Expression

def eval {σ : Type v} (v : σ → ZFSet.{u}) : Expression σ → ZFSet.{u}
  | .leaf z => v z
  | .node k a b c => k.eval (a.eval v) (b.eval v) (c.eval v)

def bind {σ : Type v} {τ : Type w} (f : σ → Expression τ) : Expression σ → Expression τ
  | .leaf z => f z
  | .node k a b c => .node k (a.bind f) (b.bind f) (c.bind f)

theorem eval_bind {σ : Type v} {τ : Type w} (f : σ → Expression τ) (v : τ → ZFSet.{u}) (t : Expression σ) :
    (t.bind f).eval v = t.eval (fun i => (f i).eval v) := by
  induction t with
  | leaf => rfl
  | node k a b c ha hb hc => simp only [bind,eval,ha,hb,hc]

theorem mem_rud {a x : ZFSet.{u}} : x ∈ rud a ↔
    ∃ t : Expression (Option a.toSet), t.eval (fun i => i.elim a Subtype.val) = x := by
  let S : Set ZFSet := {z | ∃ t : Expression (Option a.toSet), t.eval (fun i => i.elim a Subtype.val) = z}
  have closed : Closed S := by
    apply (Basis.closed_iff (A := S) ⟨a,.leaf none,rfl⟩).2
    rintro k _ _ _ ⟨s,rfl⟩ ⟨t,rfl⟩ ⟨v,rfl⟩
    exact ⟨.node k s t v,rfl⟩
  refine ⟨fun h => closure_least closed (a := Insert.insert a a) (fun z hz => ?_) h,?_⟩
  · rcases ZFSet.mem_insert_iff.1 hz with rfl | h
    · exact ⟨.leaf none,rfl⟩
    · exact ⟨.leaf (some ⟨z,h⟩),rfl⟩
  · rintro ⟨t,rfl⟩
    induction t with
    | leaf j =>
      apply subset_closure _
      cases j with
      | none => exact ZFSet.mem_insert_iff.2 (Or.inl rfl)
      | some z => exact ZFSet.mem_insert_iff.2 (Or.inr z.2)
    | node k _ _ _ ha hb hc => exact Basis.of_closed (closure_closed _) k ha hb hc

/-- Every member of J_α is given by a finite term in the earlier J-levels. -/
theorem mem_level_iff (α : Ordinal.{u}) (x : ZFSet.{u}) : x ∈ level α ↔
    ∃ t : Expression (Iio α), t.eval (fun β => level β.1) = x := by
  induction α using WellFoundedLT.induction generalizing x with
  | ind α ih =>
    constructor
    · intro h
      obtain ⟨β,hβ,hx⟩ := mem_level.1 h
      obtain ⟨t,he⟩ := mem_rud.1 hx
      have leaf (j : Option (level β).toSet) : ∃ s : Expression (Iio α),
          s.eval (fun γ => level γ.1) = j.elim (level β) Subtype.val := by
        cases j with
        | none => exact ⟨.leaf ⟨β,hβ⟩,rfl⟩
        | some z =>
          obtain ⟨s,hs⟩ := (ih β hβ z.1).1 z.2
          let r (γ : Iio β) : Expression (Iio α) := .leaf ⟨γ.1,γ.2.trans hβ⟩
          exact ⟨s.bind r,(eval_bind r _ _).trans hs⟩
      choose f hf using leaf
      exact ⟨t.bind f,(eval_bind f _ _).trans ((congrArg t.eval (funext hf)).trans he)⟩
    · rintro ⟨t,rfl⟩
      induction t with
      | leaf j => exact level_mem_level j.2
      | node k _ _ _ ha hb hc => exact Basis.of_closed (level_closed _) k ha hb hc

private def index (k : Basis) : ℕ := Fintype.equivFin Basis k

private def ofIndex (n : ℕ) : Basis :=
  if h : n < Fintype.card Basis then (Fintype.equivFin Basis).symm ⟨n,h⟩ else .singleton

private theorem ofIndex_index (k : Basis) : ofIndex (index k) = k := by
  rw [ofIndex,index,dif_pos (Fintype.equivFin Basis k).2]
  exact (Fintype.equivFin Basis).symm_apply_apply k

/-- Postfix strings with ordinal parameters and natural-number operation symbols. -/
def word {σ : Type v} {τ : Type w} (f : σ → τ) : Expression σ → List (ℕ ⊕ τ)
  | .leaf i => [.inr (f i)]
  | .node k a b c => a.word f ++ b.word f ++ c.word f ++ [.inl (index k)]

private def step {τ : Type w} (v : τ → ZFSet.{u}) (s : List ZFSet.{u}) : ℕ ⊕ τ → List ZFSet.{u}
  | .inr i => v i :: s
  | .inl n => match s with
    | c :: b :: a :: q => (ofIndex n).eval a b c :: q
    | _ => []

def run {τ : Type w} (v : τ → ZFSet.{u}) (p : List (ℕ ⊕ τ)) (s : List ZFSet.{u}) : List ZFSet.{u} :=
  p.foldl (step v) s

theorem run_word {σ : Type v} {τ : Type w} (f : σ → τ) (v : τ → ZFSet.{u})
    (t : Expression σ) (s : List ZFSet.{u}) :
    run v (t.word f) s = t.eval (v ∘ f) :: s := by
  induction t generalizing s with
  | leaf i => rfl
  | node k a b c ha hb hc =>
    simp only [run] at ha hb hc ⊢
    simp only [word,List.foldl_append,ha,hb,hc,List.foldl_cons,List.foldl_nil,step,ofIndex_index,eval]

theorem exists_word (α : Ordinal.{u}) (x : (level α).toSet) :
    ∃ p : List (ℕ ⊕ α.toType), run (fun i => level (Ordinal.typein (α := α.toType) (· < ·) i)) p [] = [x.1] := by
  obtain ⟨t,ht⟩ := (mem_level_iff α x.1).1 x.2
  let f (j : Iio α) : α.toType := Ordinal.enum (α := α.toType) (· < ·) ⟨j.1,by simpa only [Ordinal.type_toType] using j.2⟩
  refine ⟨t.word f,?_⟩
  rw [run_word,← ht]
  have he : ((fun i => level (Ordinal.typein (α := α.toType) (· < ·) i)) ∘ f) = fun j : Iio α => level j.1 := by
    funext j; simp only [Function.comp_apply,f,Ordinal.typein_enum]
  rw [he]

end Expression

theorem size_level_le (α : Ordinal.{u}) : Levy.size (level α) ≤ max ℵ₀ α.card := by
  choose p hp using Expression.exists_word α
  have inj : Function.Injective p := fun {x y} h => by
    apply Subtype.ext
    exact List.cons.inj ((hp x).symm.trans (h ▸ hp y)) |>.1
  have h := Cardinal.mk_le_of_injective (inj.comp (equivShrink.{u} (level α).toSet).symm.injective)
  apply h.trans
  calc
    #(List (ℕ ⊕ α.toType)) ≤ max ℵ₀ #(ℕ ⊕ α.toType) := mk_list_le_max _
    _ = max ℵ₀ α.card := by simp only [mk_sum,mk_nat,lift_aleph0,mk_toType,lift_id,lift_uzero,add_eq_max le_rfl]; exact max_eq_right (le_max_left _ _)

/-- The cardinality of every nonempty J-level. -/
theorem size_level {α : Ordinal.{u}} (ha : 0 < α) : Levy.size (level α) = max ℵ₀ α.card := by
  apply (size_level_le α).antisymm
  apply max_le
  · let f (n : ULift.{u} ℕ) : (level α).toSet := ⟨Constructible.ordinal (n.down : Ordinal.{u}),
      (ordinal_mem_level _ _).2 ((Ordinal.nat_lt_omega0 _).trans_le (by
        simpa only [mul_one] using (mul_le_mul_left' (Order.one_le_iff_pos.2 ha) Ordinal.omega0)))⟩
    have hi : Function.Injective f := by
      intro n m h; apply ULift.ext
      have H := congrArg (fun x : (level α).toSet => x.1.rank) h
      change (Constructible.ordinal (n.down : Ordinal.{u})).rank = (Constructible.ordinal (m.down : Ordinal.{u})).rank at H
      simpa only [Constructible.rank_ordinal,Nat.cast_inj] using H
    simpa only [mk_uLift,mk_nat,lift_aleph0] using mk_le_of_injective ((equivShrink.{u} (level α).toSet).injective.comp hi)
  · let f (i : α.toType) : (level α).toSet := ⟨Constructible.ordinal (Ordinal.typein (α := α.toType) (· < ·) i),by
      apply (ordinal_mem_level _ _).2
      apply (Ordinal.typein_lt_self i).trans_le
      simpa only [one_mul] using mul_le_mul_right' (show (1 : Ordinal.{u}) ≤ Ordinal.omega0 by simpa using (Ordinal.nat_lt_omega0 1).le) α⟩
    have hi : Function.Injective f := by
      intro i j h
      apply (Ordinal.typein (α := α.toType) (· < ·)).injective
      simpa only [f,Constructible.rank_ordinal] using congrArg (fun x : (level α).toSet => x.1.rank) h
    simpa only [mk_toType] using mk_le_of_injective ((equivShrink.{u} (level α).toSet).injective.comp hi)

end
end Square.Jensen
