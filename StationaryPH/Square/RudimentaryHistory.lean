import StationaryPH.Square.AuxiliaryHistory

namespace Square.Jensen
open Set Forcing Forcing.SetFormula FirstOrder
open Constructible (ordinal mem_ordinal)
open Auxiliary (part part_pair partTerm)
open scoped Ordinal
universe u
noncomputable section

/-- A hierarchy computed by a rudimentary operation on its earlier rows. -/
structure RudHistory where
  state : Ordinal.{u} → ZFSet.{u}
  term : Term (Fin 2)
  recovers {θ : Ordinal.{u}} {g : ZFSet.{u}}
      (dom : ∀ i < θ, ∃ p ∈ g, part false p = ordinal i)
      (eq : ∀ i < θ, ∀ p ∈ g, part false p = ordinal i → part true p = state i) :
    term.eval ![g,ordinal θ] = state θ

namespace RudHistory
variable (H : RudHistory.{u})
open Term

def previous (g i : ZFSet.{u}) := H.term.eval ![g,i]

def valid (g a : ZFSet.{u}) : Prop :=
  (∀ i ∈ a, ∃ p ∈ g, part false p = i) ∧
    ∀ p ∈ g, part false p ∈ a → part true p = H.previous g (part false p)

theorem eq_state {θ : Ordinal.{u}} {g : ZFSet.{u}} (h : H.valid g (ordinal θ)) : H.previous g (ordinal θ) = H.state θ := by
  have dom (i) (hi : i < θ) := h.1 (ordinal i) (mem_ordinal.2 ⟨i,hi,rfl⟩)
  apply H.recovers dom
  intro i hi p hp eq
  induction i using WellFoundedLT.induction generalizing p with
  | ind i ih =>
    rw [h.2 p hp (eq.symm ▸ mem_ordinal.2 ⟨i,hi,rfl⟩),eq]
    exact H.recovers (fun j hj => dom j (hj.trans hi)) (fun j hj => ih j hj (hj.trans hi))

def graph (θ : Ordinal.{u}) := ZFSet.range (fun i : Iio θ => ZFSet.pair (ordinal i.1) (H.state i.1))

theorem valid_graph (θ : Ordinal.{u}) : H.valid (H.graph θ) (ordinal θ) := by
  have dom {i} (lt : i < θ) : ZFSet.pair (ordinal i) (H.state i) ∈ H.graph θ := ZFSet.mem_range.2 ⟨⟨i,lt⟩,rfl⟩
  constructor
  · intro t ht
    obtain ⟨i,lt,rfl⟩ := mem_ordinal.1 ht
    exact ⟨_,dom lt,part_pair false _ _⟩
  · intro p hp _
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hp
    simp only [part_pair]
    apply Eq.symm
    refine H.recovers (fun j lt => ⟨_,dom (lt.trans i.2),part_pair false _ _⟩) ?_
    intro j _ p hp he
    obtain ⟨k,rfl⟩ := ZFSet.mem_range.1 hp
    rw [part_pair] at he ⊢
    exact congrArg H.state (show k.1 = j by simpa only [Constructible.rank_ordinal] using congrArg ZFSet.rank (show ordinal k.1 = ordinal j from he))

def field {ι : Type} (b : Bool) (p : Term ι) := (partTerm b).substitute (fun _ => p)

theorem eval_field {ι : Type} (b : Bool) (p : Term ι) (ρ : ι → ZFSet.{u}) :
    (field b p).eval ρ = part b (p.eval ρ) := eval_substitute _ _ _

private def prev {ι : Type} (g a : Term ι) : Term ι := H.term.substitute ![g,a]

private theorem eval_prev {ι : Type} (g a : Term ι) (ρ : ι → ZFSet.{u}) :
    (H.prev g a).eval ρ = H.previous (g.eval ρ) (a.eval ρ) := by
  refine (eval_substitute _ _ _).trans (congrArg H.term.eval ?_)
  funext i; fin_cases i <;> rfl

theorem bounded_history : Bounded (fun v : Fin 3 → ZFSet.{u} => H.valid (v 0) (v 1) ∧ v 2 = H.previous (v 0) (v 1)) := by
  have hdom : Bounded (fun v : Fin 3 → ZFSet.{u} => ∀ i ∈ v 1, ∃ p ∈ v 0, part false p = i) := by
    have base := simple_eq ((field false (Term.var (none : Option (Option (Fin 3))))).simple)
      (simple_var (some none))
    apply (Bounded.all 1 ((simple_var (some (0 : Fin 3))).exists_mem id base)).congr
    intro v
    exact forall_congr' fun i => imp_congr_right fun _ => exists_congr fun p => and_congr_right fun _ => by
      rw [eval_field]; rfl
  let lhs := field false (Term.var (none : Option (Fin 3)))
  let rhs := field true (Term.var (none : Option (Fin 3)))
  have first := simple_mem lhs.simple (simple_var (some 1))
  have second := simple_eq rhs.simple ((H.prev (.var (some 0)) lhs).simple)
  have hstep := Bounded.all (0 : Fin 3) (first.imp second)
  have result := simple_eq (simple_var (2 : Fin 3)) ((H.prev (.var 0) (.var 1)).simple)
  apply ((hdom.conj hstep).conj result).congr
  intro v
  simp only [lhs,rhs,eval_field,eval_prev,Term.eval,env,Option.elim_none,Option.elim_some]
  rfl

def formula {ι : Type} (a y : ι) : Fml ι := exSets fun i g =>
  H.bounded_history.choose.formula ![g,i a,i y]

theorem realize_formula {W : Set ZFSet.{u}} (hw : Transitive W) {ι : Type} (ρ : ι → W) (a y : ι) :
    (H.formula a y).Realize ρ ↔ ∃ g ∈ W, H.valid g (ρ a).1 ∧ (ρ y).1 = H.previous g (ρ a).1 := by
  simp only [formula,realize_exSets,Delta.absolute hw]
  apply Iff.trans (exists_congr fun z : W => H.bounded_history.choose_spec _)
  exact ⟨fun ⟨z,h⟩ => ⟨z.1,z.2,h⟩,fun ⟨z,hz,h⟩ => ⟨⟨z,hz⟩,h⟩⟩

theorem eq_of_realize {W : Set ZFSet.{u}} (hw : Transitive W) {ι : Type} (ρ : ι → W) {a y : ι} {θ : Ordinal.{u}}
    (ha : (ρ a).1 = ordinal θ) (h : (H.formula a y).Realize ρ) : (ρ y).1 = H.state θ := by
  obtain ⟨g,_,hv,e⟩ := (H.realize_formula hw ρ _ _).1 h
  rw [ha] at hv e
  exact e.trans (H.eq_state hv)

theorem realize_of_graph {W : Set ZFSet.{u}} (hw : Transitive W) {ι : Type} (ρ : ι → W) {a y : ι} {θ : Ordinal.{u}}
    (ha : (ρ a).1 = ordinal θ) (hg : H.graph θ ∈ W) (hy : (ρ y).1 = H.state θ) : (H.formula a y).Realize ρ := by
  apply (H.realize_formula hw ρ _ _).2
  rw [ha,hy]
  exact ⟨_,hg,H.valid_graph _,(H.eq_state (H.valid_graph _)).symm⟩

theorem state_mem_of_graph {α ξ : Ordinal.{u}} (lt : ξ < ω * α) (hg : H.graph ξ ∈ level α) : H.state ξ ∈ level α := by
  have e := H.eq_state (H.valid_graph ξ)
  rw [← e]
  exact Closed.term (level_closed α) H.term _ (fun i => by
    fin_cases i
    · exact hg
    · exact (ordinal_mem_level _ _).2 lt)

theorem graph_succ (ξ : Ordinal.{u}) : H.graph (Order.succ ξ) = Insert.insert (ZFSet.pair (ordinal ξ) (H.state ξ)) (H.graph ξ) := by
  apply ZFSet.ext; intro z
  simp only [graph,ZFSet.mem_range,ZFSet.mem_insert_iff]
  constructor
  · rintro ⟨⟨j,hj⟩,e⟩
    exact (lt_or_eq_of_le (Order.lt_succ_iff.1 (show j < Order.succ ξ from hj))).elim (fun h => Or.inr ⟨⟨j,h⟩,e⟩) (fun h => Or.inl (h ▸ e.symm))
  · rintro (rfl | ⟨⟨j,hj⟩,e⟩)
    · exact ⟨⟨ξ,Order.lt_succ ξ⟩,rfl⟩
    · exact ⟨⟨j,(show j < ξ from hj).trans (Order.lt_succ ξ)⟩,e⟩

private theorem decompose {ξ α : Ordinal.{u}} (h : ξ < ω * α) : ∃ β < α, ∃ n : ℕ, ω * β + n = ξ := by
  obtain ⟨n,he⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt ξ Ordinal.omega0_ne_zero)
  exact ⟨ξ / ω,(Ordinal.div_lt Ordinal.omega0_ne_zero).2 h,n,he ▸ Ordinal.div_add_mod ξ ω⟩

private theorem history_mem_succ (α : Ordinal.{u}) : ∀ n : ℕ, H.graph (ω * α + n) ∈ level (Order.succ α) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    let W := (level α).toSet
    have tr : Transitive W := fun {_ _} h hz => level_transitive α _ h hz
    have has {ξ : Ordinal.{u}} (lt : ξ < ω*α) : H.graph ξ ∈ W := by
      obtain ⟨β,hβ,n,rfl⟩ := decompose lt
      exact level_mono (Order.succ_le_iff.2 hβ) (ih β hβ n)
    have base : H.graph (ω*α) ∈ level (Order.succ α) := by
      let φ : Fml (Unit ⊕ Empty) := exSets fun l i => exSets fun m y =>
        ordinalF (m i) ⊓ (isPair (m (l (Sum.inl ()))) (m i) y ⊓ H.formula (m i) y)
      rw [level_succ]
      apply Def_subset_rud
      apply Constructible.definable_subset _ φ Empty.elim
      · intro z
        simp only [φ,realize_exSets,Language.Formula.realize_inf,realize_ordinalF tr,realize_isPair tr,
          extend,Sum.elim_inr,Sum.elim_inl,graph,ZFSet.mem_range]
        constructor
        · rintro ⟨t,he⟩
          let i : W := ⟨ordinal t.1,(ordinal_mem_level _ _).2 t.2⟩
          let y : W := ⟨H.state t.1,H.state_mem_of_graph t.2 (has t.2)⟩
          exact ⟨i,y,Constructible.ordinal_isOrdinal _,he.symm,H.realize_of_graph tr _ rfl (has t.2) rfl⟩
        · rintro ⟨i,y,ho,he,hy⟩
          have oi := (Constructible.ordinal_rank_eq ho).symm
          have h := H.eq_of_realize tr _ oi hy
          have lt := (ordinal_mem_level _ _).1 (oi ▸ i.2 : ordinal i.1.rank ∈ level α)
          exact ⟨⟨i.1.rank,lt⟩,(congrArg₂ ZFSet.pair oi.symm h.symm).trans he.symm⟩
      · intro z hz
        obtain ⟨t,rfl⟩ := ZFSet.mem_range.1 hz
        exact Closed.pairCode (level_closed _) ((ordinal_mem_level _ _).2 t.2) (H.state_mem_of_graph t.2 (has t.2))
    intro n
    induction n with
    | zero => simpa using base
    | succ n h =>
      let ξ := ω * α + n
      have lt : ξ < ω * Order.succ α := by rw [Ordinal.mul_succ]; exact add_lt_add_left (Ordinal.nat_lt_omega0 n) _
      rw [Nat.cast_succ,← add_assoc,← Order.succ_eq_add_one,graph_succ]
      exact Closed.insert (level_closed _) (Closed.pairCode (level_closed _) ((ordinal_mem_level _ _).2 lt)
        (H.state_mem_of_graph lt h)) h

theorem graph_mem {α ξ : Ordinal.{u}} (h : ξ < ω * α) : H.graph ξ ∈ level α := by
  obtain ⟨β,hβ,n,rfl⟩ := decompose h
  exact level_mono (Order.succ_le_iff.2 hβ) (H.history_mem_succ β n)

theorem state_mem {α ξ : Ordinal.{u}} (h : ξ < ω * α) : H.state ξ ∈ level α := H.state_mem_of_graph h (H.graph_mem h)

theorem realize_in_level {α ξ : Ordinal.{u}} {ι : Type} (ρ : ι → (level α).toSet) (i y : ι)
    (hi : (ρ i).1 = ordinal ξ) : (H.formula i y).Realize ρ ↔ (ρ y).1 = H.state ξ := by
  have tr : Transitive (level α).toSet := fun {_ _} h hz => level_transitive α _ h hz
  exact ⟨H.eq_of_realize tr ρ hi,H.realize_of_graph tr ρ hi
    (H.graph_mem ((ordinal_mem_level _ _).1 (hi ▸ (ρ i).2 : ordinal ξ ∈ level α)))⟩

end RudHistory
end
end Square.Jensen
