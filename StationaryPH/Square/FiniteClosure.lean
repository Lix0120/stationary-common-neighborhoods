import StationaryPH.Square.RudDefinition

namespace Square.Jensen
open Set Function Extraction.InternalSets
universe u
noncomputable section
namespace FiniteClosure
open Term

private def join {ι : Type} (a b : Term ι) : Term ι := (Term.pair a b).sUnion

private theorem mem_join {ι : Type} (a b : Term ι) (v : ι → ZFSet.{u}) (z : ZFSet.{u}) :
    z ∈ (join a b).eval v ↔ z ∈ a.eval v ∨ z ∈ b.eval v := by
  simp only [join,Term.eval_sUnion,Term.eval,ZFSet.mem_sUnion,ZFSet.mem_pair]
  exact ⟨fun ⟨t,h,hz⟩ => h.elim (fun e => Or.inl (e ▸ hz)) (fun e => Or.inr (e ▸ hz)),
    fun h => h.elim (fun hz => ⟨_,Or.inl rfl,hz⟩) (fun hz => ⟨_,Or.inr rfl,hz⟩)⟩

private def values {ι : Type} (k : Basis) (d : Term ι) : Term ι :=
  .union d (.union d.lift (d.lift.lift.image (k.term.map ![some (some none),some none,none])))

private theorem mem_values {ι : Type} (k : Basis) (d : Term ι) (v : ι → ZFSet.{u}) (z : ZFSet.{u}) :
    z ∈ (values k d).eval v ↔ ∃ a ∈ d.eval v, ∃ b ∈ d.eval v, ∃ c ∈ d.eval v, k.eval a b c = z := by
  simp only [values,Term.mem_eval_union,Term.eval_image,Term.eval_map,ZFSet.mem_range,Term.eval_lift]
  have e (a b c : ZFSet.{u}) : (env (env (env v a) b) c) ∘ ![some (some none),some none,none] = ![a,b,c] := by
    funext i; fin_cases i <;> rfl
  constructor
  · rintro ⟨a,ha,b,hb,c,h⟩
    exact ⟨a,ha,b,hb,c.1,by simpa only [ZFSet.mem_toSet,Term.eval_lift] using c.2,(congrArg k.term.eval (e a b c.1)).symm.trans h⟩
  · rintro ⟨a,ha,b,hb,c,hc,h⟩
    exact ⟨a,ha,b,hb,⟨c,by simpa only [ZFSet.mem_toSet,Term.eval_lift] using hc⟩,(congrArg k.term.eval (e a b c)).trans h⟩

private def operations {ι : Type} (d : Term ι) (s : List Basis) : Term ι :=
  s.foldr (fun k t => join (values k d) t) d

private theorem mem_operations {ι : Type} (d : Term ι) (s : List Basis) (v : ι → ZFSet.{u}) (z : ZFSet.{u}) :
    z ∈ (operations d s).eval v ↔ z ∈ d.eval v ∨ ∃ k ∈ s, ∃ a ∈ d.eval v, ∃ b ∈ d.eval v, ∃ c ∈ d.eval v, k.eval a b c = z := by
  induction s with
  | nil => simp [operations]
  | cons k s ih =>
    change z ∈ (join (values k d) (operations d s)).eval v ↔ _
    simp only [mem_join,mem_values,ih,List.mem_cons]
    constructor
    · rintro (h | h | ⟨k',hk,h⟩)
      · exact Or.inr ⟨k,Or.inl rfl,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨k',Or.inr hk,h⟩
    · rintro (h | ⟨k',hk,h⟩)
      · exact Or.inr (Or.inl h)
      · exact hk.elim (fun e => Or.inl (e ▸ h)) (fun hh => Or.inr (Or.inr ⟨k',hh,h⟩))

/-- A rudimentary term for Jensen's operation S using the finite basis. -/
def stepTerm : Term (Fin 1) := operations (join (.var 0) (Term.var 0).singleton) Finset.univ.toList

def step (a : ZFSet.{u}) := stepTerm.eval ![a]

theorem mem_step (a z : ZFSet.{u}) : z ∈ step a ↔ z ∈ Insert.insert a a ∨
    ∃ k : Basis, ∃ x ∈ Insert.insert a a, ∃ y ∈ Insert.insert a a, ∃ w ∈ Insert.insert a a, k.eval x y w = z := by
  have h := mem_operations (join (.var (0 : Fin 1)) (Term.var 0).singleton) Finset.univ.toList ![a] z
  simp only [mem_join,Term.eval_singleton,Term.eval,Matrix.cons_val_zero,ZFSet.mem_singleton,
    Finset.mem_toList,Finset.mem_univ,true_and,exists_prop] at h
  simpa only [ZFSet.mem_insert_iff,or_comm (a := _ ∈ a)] using h

theorem subset_step (a : ZFSet.{u}) : a ⊆ step a := fun _ h => (mem_step _ _).2 (Or.inl (ZFSet.mem_insert_iff.2 (Or.inr h)))

theorem mem_self_step (a : ZFSet.{u}) : a ∈ step a := (mem_step _ _).2 (Or.inl (ZFSet.mem_insert_iff.2 (Or.inl rfl)))

theorem step_mem {W : Set ZFSet.{u}} (h : Closed W) {a : ZFSet.{u}} (ha : a ∈ W) : step a ∈ W := by
  exact Closed.term h stepTerm ![a] (fun i => Fin.cases ha (fun i => i.elim0) i)

theorem iter_mono (a : ZFSet.{u}) {m n : ℕ} (h : m ≤ n) : (step^[m]) a ⊆ (step^[n]) a := by
  induction h with
  | refl => exact fun _ h => h
  | step h ih => exact fun _ h => Function.iterate_succ_apply' step _ a ▸ subset_step _ (ih h)

/-- The finite iterations of S on a transitive set exhaust its rudimentary closure. -/
theorem mem_rud_iff_iter {a z : ZFSet.{u}} (ha : a.IsTransitive) : z ∈ rud a ↔ ∃ n : ℕ, z ∈ (step^[n]) a := by
  let W : Set ZFSet.{u} := {x | ∃ n : ℕ, x ∈ (step^[n]) a}
  have aw : a ∈ W := ⟨1,mem_self_step a⟩
  have base : (Insert.insert a a : ZFSet).toSet ⊆ W := fun _ h =>
    (ZFSet.mem_insert_iff.1 h).elim (fun e => e ▸ aw) (fun h => ⟨0,h⟩)
  have c : Closed W := by
    apply (Basis.closed_iff (show W.Nonempty from ⟨a,aw⟩)).2
    rintro k x y z ⟨i,hi⟩ ⟨j,hj⟩ ⟨l,hl⟩
    let n := max (max i j) l
    have h (x) {s : ℕ} (le : s ≤ n) (hx : x ∈ (step^[s]) a) : x ∈ Insert.insert ((step^[n]) a) ((step^[n]) a) :=
      ZFSet.mem_insert_iff.2 (Or.inr (iter_mono a le hx))
    refine ⟨n+1,(Function.iterate_succ_apply' step n a).symm ▸ (mem_step _ _).2 (Or.inr
      ⟨k,x,h _ ((le_max_left _ _).trans (le_max_left _ _)) hi,y,h _ ((le_max_right _ _).trans (le_max_left _ _)) hj,
        z,h _ (le_max_right _ _) hl,rfl⟩)⟩
  refine ⟨fun h => closure_least c base h,fun ⟨n,h⟩ => ?_⟩
  have mem : (step^[n]) a ∈ rud a := by
    clear h
    induction n with
    | zero => exact subset_closure _ (ZFSet.mem_insert_iff.2 (Or.inl rfl))
    | succ n ih => rw [Function.iterate_succ_apply']; exact step_mem (closure_closed _) ih
  exact rud_transitive ha _ mem h

end FiniteClosure
end
end Square.Jensen
