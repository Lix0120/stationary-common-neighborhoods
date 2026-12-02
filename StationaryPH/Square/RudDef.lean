import StationaryPH.Square.RudSimple

namespace Square.Jensen
open Set FirstOrder Forcing Forcing.SetFormula
universe u
noncomputable section

/-- A bounded formula whose parameters may include the whole domain A. A free
variable assigned none denotes A; a free variable assigned some i denotes p_i. -/
def Delta.toFml {α β : Type} (r : α → Option β) : Delta α → Fml β
  | .mem i j => match r i,r j with
    | none,_ => ⊥
    | some _,none => (⊥ : Fml β).not
    | some x,some y => isMem x y
  | .neg φ => (φ.toFml r).not
  | .conj φ ψ => φ.toFml r ⊓ ψ.toFml r
  | .all i φ =>
    let b (l : β → β ⊕ Unit) (z : β ⊕ Unit) :=
      φ.toFml (fun t : Option _ => t.elim (some z) (fun j => (r j).map l))
    match r i with
    | none => allSets b
    | some j => allIn j b

theorem Delta.realize_toFml {A : ZFSet.{u}} (hA : A.IsTransitive) {α β : Type}
    (r : α → Option β) (φ : Delta α) (p : β → A.toSet) :
    (φ.toFml r).Realize p ↔ φ.eval (fun i => (r i).elim A (fun j => (p j).1)) := by
  induction φ generalizing β with
  | mem i j =>
    simp only [Delta.toFml,Delta.eval]
    cases h : r i <;> cases k : r j <;> simp only [Option.elim_none,Option.elim_some,
      Language.Formula.realize_bot,Language.Formula.realize_not,realize_isMem,not_false_eq_true]
    · exact ⟨False.elim,ZFSet.mem_irrefl _⟩
    · exact ⟨False.elim,fun hn => ZFSet.mem_irrefl A (hA _ (p _).2 hn)⟩
    · exact ⟨fun _ => (p _).2,fun _ => trivial⟩
  | neg φ ih => exact not_congr (ih _ _)
  | conj φ ψ ih jh => simpa only [Delta.toFml,Language.Formula.realize_inf,Delta.eval] using and_congr (ih r p) (jh r p)
  | all i φ ih =>
    simp only [Delta.toFml,Delta.eval]
    let k (z : A.toSet) := Sum.elim p (fun _ : Unit => z)
    let t : Option _ → Option (β ⊕ Unit) :=
      fun a => a.elim (some (Sum.inr ())) (fun j => (r j).map Sum.inl)
    have eq (z : A.toSet) : (fun a => (t a).elim A (fun j => (k z j).1)) =
        env (fun i => (r i).elim A (fun j => (p j).1)) z.1 := by
      funext a
      cases a with
      | none => rfl
      | some a => cases h : r a <;> simp [t,k,h,env]
    have H (z : A.toSet) := (ih t (k z)).trans (iff_of_eq (congrArg φ.eval (eq z)))
    cases hi : r i with
    | none =>
      rw [realize_allSets]
      exact ⟨fun h z hz => (H ⟨z,hz⟩).1 (h _),fun h z => (H z).2 (h z.1 z.2)⟩
    | some j =>
      have ht : Transitive A.toSet := fun {_ _} h hy => hA _ h hy
      rw [realize_allIn ht]
      exact ⟨fun h z hz => (H _).1 (h z hz),fun h z hz => (H _).2 (h z hz)⟩

/-- A rudimentary-closure element has a simple presentation using A and finitely
many parameters in A. -/
theorem simple_presentation {A x : ZFSet.{u}} (hx : x ∈ rud A) :
    ∃ (n : ℕ) (p : Fin n → A.toSet) (g : (Option (Fin n) → ZFSet.{u}) → ZFSet.{u}),
      Simple g ∧ g (env (fun i => (p i).1) A) = x := by
  classical
  let S : Set ZFSet.{u} := {z | ∃ (n : ℕ) (p : Fin n → A.toSet) (g : (Option (Fin n) → ZFSet.{u}) → ZFSet.{u}),
      Simple g ∧ g (env (fun i => (p i).1) A) = z}
  apply closure_least (A := S) (a := insert A A) _ _ hx
  · intro n h x hi
    choose m p g hg he using hi
    let T := Σ i : Fin n, Fin (m i)
    let e := Fintype.equivFin T
    let q (k : Fin (Fintype.card T)) := p (e.symm k).1 (e.symm k).2
    let r (i : Fin n) : Option (Fin (m i)) → Option (Fin (Fintype.card T)) :=
      Option.map (fun j => e ⟨i,j⟩)
    refine ⟨Fintype.card T,q,fun v => h.eval (fun i => g i (v ∘ r i)),h.simple.comp _ (fun i => (hg i).map _),?_⟩
    apply congrArg h.eval
    funext i
    rw [← he i]
    apply congrArg (g i)
    funext j
    cases j with
    | none => rfl
    | some j => exact congrArg (fun s : T => (p s.1 s.2).1) (e.symm_apply_apply ⟨i,j⟩)
  · intro z hz
    rcases ZFSet.mem_insert_iff.1 hz with rfl | h
    · exact ⟨0,Fin.elim0,fun v => v none,simple_var _,rfl⟩
    · exact ⟨1,fun _ => ⟨z,h⟩,fun v => v (some 0),simple_var _,rfl⟩

/-- Jensen, Corollary 1.7. The subsets of a transitive A in rud(A) are precisely
the subsets definable over A with parameters. -/
theorem mem_Def_iff_rud {A b : ZFSet.{u}} (ha : A.IsTransitive) :
    b ∈ Constructible.Def A ↔ b ⊆ A ∧ b ∈ rud A := by
  refine ⟨fun h => ⟨(Constructible.mem_Def.1 h).1,Def_subset_rud _ h⟩,?_⟩
  rintro ⟨hb,h⟩
  obtain ⟨n,p,g,hg,rfl⟩ := simple_presentation h
  let r : Option (Fin n) → Option (Unit ⊕ Fin n) := Option.map Sum.inr
  obtain ⟨φ,hφ⟩ := hg.mem r (some (Sum.inl ()))
  refine Constructible.mem_Def.2 ⟨hb,n,φ.toFml id,p,?_⟩
  intro y
  let v : Unit ⊕ Fin n → A.toSet := Sum.elim (fun _ => y) p
  have eq : env (fun j => (v j).1) A ∘ r = env (fun j => (p j).1) A := by
    funext j; cases j <;> rfl
  have H := (φ.realize_toFml ha id v).trans (hφ (env (fun j => (v j).1) A))
  simpa only [eq] using H.symm

end
end Square.Jensen
