import StationaryPH.Square.OrdinalProjection

namespace Square.Jensen
open Set Function
open Projection (add AllAmenable Projects)
open Constructible (ordinal)
open scoped Ordinal
universe u
noncomputable section

/-- The bounded collection scheme, with partial relations allowed when
strong collection is requested. -/
def Collection (α : Ordinal.{u}) (strong : Bool) : Prop :=
  ∀ (n : ℕ) (φ : Delta (Option (Option (Fin n)))) (p : Fin n → (level α).toSet) (d : (level α).toSet),
    let R := fun (x y : (level α).toSet) => φ.eval (env (env (fun i => (p i).1) x.1) y.1)
    (strong = true ∨ ∀ x : (level α).toSet, x.1 ∈ d.1 → ∃ y, R x y) →
    ∃ b : (level α).toSet, ∀ x : (level α).toSet, x.1 ∈ d.1 → (∃ y, R x y) → ∃ y, y.1 ∈ b.1 ∧ R x y

/-- Jensen's admissibility axioms for a pure transitive J-level. -/
structure Admissible (α : Ordinal.{u}) : Prop where
  empty_mem : ∅ ∈ level α
  pair_mem : ∀ a b : (level α).toSet, ({a.1,b.1} : ZFSet.{u}) ∈ level α
  union_mem : ∀ a : (level α).toSet, ZFSet.sUnion a.1 ∈ level α
  separation : ∀ (n : ℕ) (φ : Delta (Option (Fin n))) (p : Fin n → (level α).toSet) (u : (level α).toSet),
    u.1.sep (fun z => φ.eval (env (fun i => (p i).1) z)) ∈ level α
  collection : Collection α false

def StronglyAdmissible (α : Ordinal.{u}) := Admissible α ∧ AllAmenable α

private theorem admissible_of_collection {α : Ordinal.{u}} (h : 0 < α) (col : Collection α false) : Admissible α := by
  have ne : (level α).toSet.Nonempty := ⟨level 0,level_mem_level h⟩
  refine ⟨Expression.natCode_mem_closed (level_closed _) ne 0,?_,?_,?_,col⟩
  · intro a b
    exact level_closed α (.pair (0 : Fin 2) 1) ![a.1,b.1] (fun i => by fin_cases i; exacts [a.2,b.2])
  · intro a
    have ht := Closed.term (level_closed α) (Term.var (0 : Fin 1)).sUnion ![a.1] (fun i => by fin_cases i; exact a.2)
    simpa only [Term.eval_sUnion] using ht
  · intro n φ p u
    let f : Fin (n+1) → ZFSet.{u} := Fin.cons u.1 (fun i => (p i).1)
    let t := (Term.var (0 : Fin (n+1))).separate (φ.map (Option.map Fin.succ))
    have ht : t.eval f ∈ level α := Closed.term (level_closed α) t f (Fin.forall_fin_succ.2 ⟨u.2,fun i => (p i).2⟩)
    suffices eq : u.1.sep (fun z => φ.eval (env (fun i => (p i).1) z)) = t.eval f from eq ▸ ht
    apply ZFSet.ext; intro z; rw [ZFSet.mem_sep,Term.mem_separate,Delta.eval_map,env_comp_map]
    exact Iff.rfl

private theorem collection_one : Collection.{u} 1 true := by
  classical
  intro n φ p d R _
  letI : Fintype d.1.toSet := (Projection.finite_of_mem_one d.2).fintype
  let x (a : d.1.toSet) : (level 1).toSet := ⟨a.1,level_transitive _ _ d.2 a.2⟩
  let y (a : d.1.toSet) := if h : ∃ y, R (x a) y then h.choose else d
  let e := Fintype.equivFin d.1.toSet
  let f (i : Fin (Fintype.card d.1.toSet)) := (y (e.symm i)).1
  let b : (level 1).toSet := ⟨ZFSet.range f,Satisfaction.range_fin_mem (level_closed _) ⟨d.1,d.2⟩ f (fun _ => (y _).2)⟩
  refine ⟨b,fun z hz h => ?_⟩
  let a : d.1.toSet := ⟨z.1,hz⟩
  have hy : R (x a) (y a) := by
    have t : ∃ w, R (x a) w := h
    simpa only [y,dif_pos t] using t.choose_spec
  exact ⟨y a,ZFSet.mem_range.2 ⟨e a,congrArg (fun a => (y a).1) (e.symm_apply_apply a)⟩,hy⟩

private theorem collection_limit {α : Ordinal.{u}} (lim : Order.IsSuccLimit α) (am : AllAmenable α) : Collection α true := by
  intro n φ p d R _
  let v := add p d
  have earlier (i : Option (Fin n)) : ∃ γ < α, (v i).1 ∈ level γ := by
    obtain ⟨γ,lt,hγ⟩ := mem_level.1 (v i).2
    exact ⟨Order.succ γ,lim.succ_lt lt,level_succ γ ▸ hγ⟩
  choose f hf hm using earlier
  let γ := Finset.univ.sup f
  have lt : γ < α := (Finset.sup_lt_iff (bot_le.trans_lt (hf none))).2 fun i _ => hf i
  have hv (i) : (v i).1 ∈ level γ := level_mono (Finset.le_sup (f := f) (Finset.mem_univ i)) (hm i)
  let S := (level γ).toSet
  have sub : S ⊆ (level α).toSet := level_mono lt.le
  have ne : S.Nonempty := ⟨d.1,hv none⟩
  have tr : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ S → y ∈ x → y ∈ S := fun {_ _} hx hy => level_transitive _ _ hx hy
  have pairs : ∀ x ∈ S, ∀ y ∈ S, ZFSet.pair x y ∈ S := fun _ hx _ hy => Closed.pairCode (level_closed _) hx hy
  obtain ⟨β,le,eq⟩ := Skolem.image_eq_level sub ne tr pairs
  have βlt : β < α := lt_of_le_of_ne le (fun e => (Projection.allAmenable_iff α).1 am (Projection.of_image_eq lt (e ▸ eq)))
  have hc : Skolem.WitnessClosed ∅ (Skolem.image ∅ α S) α := Skolem.image_witnessClosed (Skolem.amenable_empty _) sub ne pairs
  have incl : S ⊆ Skolem.image ∅ α S := Skolem.subset_image (Skolem.amenable_empty _) sub
  refine ⟨⟨level β,level_mem_level βlt⟩,fun x hx => ?_⟩
  rintro ⟨y,hy⟩
  let w (i : Option (Fin n)) : Skolem.image ∅ α S :=
    i.elim ⟨x.1,incl (tr (hv none) hx)⟩ (fun k => ⟨(p k).1,incl (hv (some k))⟩)
  have ew : (fun i => (w i).1) = env (fun i => (p i).1) x.1 := by funext i; cases i <;> rfl
  have ex : ∃ y : (level α).toSet, (PredicateDelta.pure φ).eval (∅ : Set ZFSet.{u}) (env (fun i => (w i).1) y.1) :=
    ⟨y,by rw [ew]; exact hy⟩
  obtain ⟨z,hz⟩ := hc (.pure φ) w ex
  have zb : z.1 ∈ (level β).toSet := by rw [← eq]; exact z.2
  change φ.eval (env (fun i => (w i).1) z.1) at hz
  rw [ew] at hz
  exact ⟨⟨z.1,level_mono le zb⟩,zb,hz⟩

theorem strongCollection_of_amenable (α : Ordinal.{u}) (am : AllAmenable α) : Collection α true := by
  induction α using Ordinal.limitRecOn with
  | H₁ => intro n φ p d; exact (ZFSet.not_mem_empty _ (by simpa only [level_zero] using d.2)).elim
  | H₂ γ _ =>
    rcases eq_or_lt_of_le (Ordinal.zero_le γ) with e|h
    · subst γ; simpa only [Order.succ_eq_add_one,zero_add] using collection_one.{u}
    · exact ((Projection.allAmenable_iff _).1 am (Projection.successor_bounded_surjection h)).elim
  | H₃ _ lim _ => exact collection_limit lim am

/-- The three equivalent conditions in Jensen's Lemma 2.13 (Kripke–Platek). -/
theorem strongAdmissible_iff {α : Ordinal.{u}} (hα : 0 < α) :
    (StronglyAdmissible α ↔ AllAmenable α) ∧
    (AllAmenable α ↔ ¬∃ η < ω*α, Projects α (ordinal η)) := by
  refine ⟨⟨And.right,fun am => ⟨admissible_of_collection hα ?_,am⟩⟩,Projection.allAmenable_iff_no_ordinal_projection α⟩
  intro n φ p d
  exact fun _ => strongCollection_of_amenable α am n φ p d (Or.inl rfl)

end
end Square.Jensen
