import StationaryPH.Square.Simple

namespace Square.Jensen
universe u
noncomputable section

theorem Simple.comp {α β : Type} {f : (α → ZFSet.{u}) → ZFSet.{u}} (hf : Simple f)
    (g : α → (β → ZFSet.{u}) → ZFSet.{u}) (hg : ∀ i, Simple (g i)) :
    Simple (fun v => f (fun i => g i v)) where
  mem {δ} r i := by
    let k : Option α → (δ → ZFSet.{u}) → ZFSet.{u} :=
      fun t => t.elim (fun w => w i) (fun j w => g j (w ∘ r))
    have hk (t) : Simple (k t) := by cases t with
      | none => exact simple_var i
      | some j => exact (hg j).map r
    exact (hf.mem some none).subst k hk
  all {δ} r P p := by
    let k : (α ⊕ δ) → (δ → ZFSet.{u}) → ZFSet.{u} :=
      Sum.elim (fun j w => g j (w ∘ r)) (fun j w => w j)
    have hk (t) : Simple (k t) := by cases t with
      | inl j => exact (hg j).map r
      | inr j => exact simple_var j
    have h := (hf.all Sum.inl (p.map (Option.map (Sum.inr (α := α))))).subst k hk
    refine h.congr fun v => forall_congr' fun z => forall_congr' fun _ => ?_
    rw [env_comp_map]; rfl

theorem Rud.mem_eval_union {n} (g : Rud (n+1)) (v : Fin (n+1) → ZFSet.{u}) (x : ZFSet.{u}) :
    x ∈ g.union.eval v ↔ ∃ z ∈ v 0, x ∈ g.eval (Fin.cons z (Fin.tail v)) := by
  rw [Rud.eval,ZFSet.mem_sUnion]; simp only [ZFSet.mem_range]
  exact ⟨fun ⟨_,⟨z,rfl⟩,h⟩ => ⟨z.1,z.2,h⟩,fun ⟨z,hz,h⟩ => ⟨_,⟨⟨z,hz⟩,rfl⟩,h⟩⟩

/-- Jensen, Lemma 1.2. Every rudimentary function is simple. -/
theorem Rud.simple {n : ℕ} (g : Rud n) : Simple (Rud.eval.{u} g) := by
  induction g with
  | proj i => exact simple_var i
  | diff i j =>
    constructor
    · intro β r y
      exact (Bounded.conj ((simple_var i).mem r y) ((simple_var j).mem r y).neg).congr
        (fun _ => ZFSet.mem_diff.symm)
    · intro β r P p
      refine (Bounded.all (r i) (((simple_var (some (r j))).mem id none).neg.imp p)).congr ?_
      intro v
      exact ⟨fun h z hz => h z (ZFSet.mem_diff.1 hz).1 (ZFSet.mem_diff.1 hz).2,
        fun h z hi hj => h z (ZFSet.mem_diff.2 ⟨hi,hj⟩)⟩
  | pair i j =>
    constructor
    · intro β r y
      have e := (simple_eq (simple_var y) (simple_var (r i))).neg
      have d := (simple_eq (simple_var y) (simple_var (r j))).neg
      refine (e.conj d).neg.congr fun v => ?_
      rw [Rud.eval,ZFSet.mem_pair]
      tauto
    · intro β r P p
      let h (i : β) := p.map (fun t : Option β => t.elim i id)
      refine ((h (r i)).conj (h (r j))).congr fun v => ?_
      change (_ ∧ _) ↔ ∀ z ∈ ({v (r i),v (r j)} : ZFSet), _
      have eq (b : β) : (v ∘ fun t : Option β => t.elim b id) = env v (v b) := by funext t; cases t <;> rfl
      simp only [eq,ZFSet.mem_pair]
      exact ⟨fun ⟨h,k⟩ z hz => hz.elim (fun he => he ▸ h) (fun he => he ▸ k),
        fun h => ⟨h _ (Or.inl rfl),h _ (Or.inr rfl)⟩⟩
  | comp g h hg hh => exact hg.comp _ hh
  | @union n g ih =>
    let r' {β : Type} (r : Fin (n+1) → β) : Fin (n+1) → Option β :=
      Fin.cons none (fun i => some (r i.succ))
    have eq {β : Type} (r : Fin (n+1) → β) (v : β → ZFSet.{u}) (z : ZFSet.{u}) :
        env v z ∘ r' r = Fin.cons z (Fin.tail (v ∘ r)) := by
      funext i; induction i using Fin.cases <;> rfl
    constructor
    · intro β r x
      refine ((simple_var (r 0)).exists_mem id (ih.mem (r' r) (some x))).congr fun v => ?_
      simp only [Rud.mem_eval_union,eq]; rfl
    · intro β r P p
      refine (Bounded.all (r 0) (ih.all (r' r) (p.map (Option.map some)))).congr fun v => ?_
      change (∀ z ∈ v (r 0), ∀ y ∈ g.eval (env v z ∘ r' r), P (env (env v z) y ∘ Option.map some)) ↔ _
      simp only [eq,env_comp_map]
      exact ⟨fun h y hy => by obtain ⟨z,hz,hzy⟩ := (g.mem_eval_union _ _).1 hy; exact h z hz y hzy,
        fun h z hz y hzy => h y ((g.mem_eval_union _ _).2 ⟨z,hz,hzy⟩)⟩

end
end Square.Jensen
