import StationaryPH.Square.InitialSegments
import StationaryPH.Square.RudEmbedding

namespace Square.Jensen
open Set Forcing Forcing.SetFormula
open Auxiliary (part part_pair)
open Constructible (ordinal)
open RudHistory (field eval_field)
open scoped Ordinal
universe u
noncomputable section

/-- Σ₁ elementarity for maps between material transitive structures. -/
def SigmaOneElementary {a b : ZFSet.{u}} (j : a.toSet → b.toSet) : Prop :=
  ∀ {n : ℕ} (φ : Delta (Option (Fin n))) (v : Fin n → a.toSet),
    (∃ y : b.toSet, φ.eval (env (fun i => (j (v i)).1) y.1)) ↔
    ∃ x : a.toSet, φ.eval (env (fun i => (v i).1) x.1)

namespace SigmaOneElementary

theorem closed {a b : ZFSet.{u}} {j : a.toSet → b.toSet} (e : SigmaOneElementary j) (cb : Closed b.toSet) : Closed a.toSet := by
  intro n f v hv
  let x (i : Fin n) : a.toSet := ⟨v i,hv i⟩
  let w (i : Fin n) := (j (x i)).1
  have h := simple_eq (simple_var (none : Option (Fin n))) (f.simple.map some)
  have ex : ∃ y : b.toSet, h.choose.eval (env w y.1) :=
    ⟨⟨f.eval w,cb f w (fun i => (j (x i)).2)⟩,(h.choose_spec _).2 rfl⟩
  obtain ⟨y,hy⟩ := (e h.choose x).1 ex
  exact ((h.choose_spec _).1 hy) ▸ y.2

theorem of_bounded_cofinal {a b : ZFSet.{u}} {j : a.toSet → b.toSet} (ha : a.IsTransitive)
    (map : ∀ {ι : Type} [Fintype ι] (φ : Delta ι) (v : ι → a.toSet),
      φ.eval (fun i => (j (v i)).1) ↔ φ.eval (fun i => (v i).1))
    (cofinal : ∀ y : b.toSet, ∃ x : a.toSet, y.1 ∈ (j x).1) : SigmaOneElementary j := by
  intro n φ v
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨x,hx⟩ := cofinal y
    let r (i : Fin n) : Option (Fin n) := some i
    let χ := (Delta.all (none : Option (Fin n)) (φ.map (Option.map r)).neg).neg
    have equiv (w : Option (Fin n) → ZFSet.{u}) : χ.eval w ↔ ∃ z ∈ w none, φ.eval (env (w ∘ r) z) := by
      simp only [χ,Delta.eval,Delta.eval_map,env_comp_map,not_forall,Classical.not_imp,not_not,exists_prop]
    let u : Option (Fin n) → a.toSet := fun i => i.elim x v
    have h := (map χ u).1 ((equiv _).2 ⟨y.1,hx,hy⟩)
    obtain ⟨z,hz,hφ⟩ := (equiv _).1 h
    exact ⟨⟨z,ha x.1 x.2 hz⟩,hφ⟩
  · rintro ⟨x,hx⟩
    let u : Option (Fin n) → a.toSet := fun i => i.elim x v
    have es : (fun i => (u i).1) = env (fun i => (v i).1) x.1 := by funext i; cases i <;> rfl
    have et : (fun i => (j (u i)).1) = env (fun i => (j (v i)).1) (j x).1 := by funext i; cases i <;> rfl
    exact ⟨j x,et ▸ (map φ u).2 (es.symm ▸ hx)⟩

private theorem bTrans {ι : Type} (i : ι) : Bounded (fun v : ι → ZFSet.{u} => (v i).IsTransitive) :=
  Bounded.all i (simple_subset (simple_var none) (simple_var (some i)))

private theorem bOrdinal {ι : Type} (i : ι) : Bounded (fun v : ι → ZFSet.{u} => (v i).IsOrdinal) :=
  ((bTrans i).conj (Bounded.all i (bTrans none))).congr fun _ => ZFSet.isOrdinal_iff_forall_mem_isTransitive.symm

private theorem covering_matrix : Bounded (fun v : Option (Fin 1) → ZFSet.{u} =>
    let w := v none
    let g := part false w
    let i := part false (part true w)
    let y := part true (part true w)
    i.IsOrdinal ∧ (Auxiliary.valid g i ∧ y = Auxiliary.previous g i) ∧ v (some 0) ∈ y) := by
  let g : Term (Option (Fin 1)) := field false Term.bound
  let i : Term (Option (Fin 1)) := field false (field true Term.bound)
  let y : Term (Option (Fin 1)) := field true (field true Term.bound)
  let p : Fin 3 → Term (Option (Fin 1)) := ![g,i,y]
  have ord := (bOrdinal (0 : Fin 1)).subst (fun _ v => i.eval v) (fun _ => i.simple)
  have h := Auxiliary.bounded_history.subst (fun j v => (p j).eval v) (fun j => (p j).simple)
  refine (ord.conj (h.conj (simple_mem (simple_var (some (0 : Fin 1))) y.simple))).congr fun v => ?_
  change ((i.eval v).IsOrdinal ∧ (Auxiliary.valid (g.eval v) (i.eval v) ∧ y.eval v = Auxiliary.previous (g.eval v) (i.eval v)) ∧ v (some 0) ∈ y.eval v) ↔ _
  simp only [g,i,y,eval_field,Term.bound,Term.eval]

private theorem part_mem {a : ZFSet.{u}} (ha : Closed a.toSet) {x : ZFSet.{u}} (b : Bool) (hx : x ∈ a) : part b x ∈ a := by
  have h := Closed.term ha (field b (Term.var (0 : Fin 1))) ![x] (fun i => by fin_cases i; exact hx)
  rw [eval_field] at h; exact h

private theorem aux_cover {a : ZFSet.{u}} {α : Ordinal.{u}} {j : a.toSet → (level α).toSet} (e : SigmaOneElementary j)
    (x : a.toSet) : ∃ ξ : Ordinal.{u}, aux ξ ∈ a ∧ x.1 ∈ aux ξ := by
  have ht : (j x).1 ∈ level α := (j x).2
  have hα : 0 < α := by
    apply lt_of_le_of_ne (Ordinal.zero_le α)
    rintro rfl; exact ZFSet.not_mem_empty _ (by simpa only [level_zero] using ht)
  have cover := (mem_aux_limit (Ordinal.isLimit_mul_left Ordinal.isLimit_omega0 hα)).1 (by simpa only [aux_omega_mul] using ht : (j x).1 ∈ aux (ω*α))
  obtain ⟨ξ,lt,hx⟩ := cover
  let w := ZFSet.pair (Auxiliary.graph ξ) (ZFSet.pair (ordinal ξ) (aux ξ))
  have hw : w ∈ level α := Closed.pairCode (level_closed _) (Auxiliary.graph_mem lt)
    (Closed.pairCode (level_closed _) ((ordinal_mem_level _ _).2 lt) (aux_omega_mul α ▸ aux_mem_aux lt))
  have test := covering_matrix.{u}
  have yes : test.choose.eval (env (fun _ : Fin 1 => (j x).1) w) := by
    apply (test.choose_spec _).2
    simp only [w,env,Option.elim_none,Option.elim_some,part_pair,Bool.false_eq_true,if_false,if_true]
    exact ⟨Constructible.ordinal_isOrdinal _,⟨Auxiliary.valid_graph _,(Auxiliary.eq_aux_of_valid (Auxiliary.valid_graph ξ)).symm⟩,hx⟩
  obtain ⟨w',h⟩ := (e test.choose (fun _ : Fin 1 => x)).1 ⟨⟨w,hw⟩,yes⟩
  obtain ⟨oi,⟨hvalid,eq⟩,hx'⟩ := (test.choose_spec _).1 h
  let i := part false (part true w'.1)
  have hi : i = ordinal i.rank := (Constructible.ordinal_rank_eq oi).symm
  change Auxiliary.valid (part false w'.1) i at hvalid
  change part true (part true w'.1) = Auxiliary.previous (part false w'.1) i at eq
  rw [hi] at hvalid eq
  have he := eq.trans (Auxiliary.eq_aux_of_valid hvalid)
  have c : Closed a.toSet := e.closed (level_closed _)
  exact ⟨i.rank,he ▸ part_mem c true (part_mem c true w'.2),he ▸ hx'⟩

/-- Jensen's condensation lemma for a Σ₁ elementary map from a transitive set into Jα. -/
theorem condensation {a : ZFSet.{u}} (ha : a.IsTransitive) {α : Ordinal.{u}} {j : a.toSet → (level α).toSet}
    (e : SigmaOneElementary j) : ∃ β : Ordinal.{u}, a = level β := by
  have hc : Closed a.toSet := e.closed (level_closed _)
  have cover (x : a.toSet) : ∃ β : Ordinal.{u}, level β ∈ a ∧ x.1 ∈ rud (level β) := by
    obtain ⟨ξ,hξ,hx⟩ := e.aux_cover x
    let β := ξ / ω
    obtain ⟨n,hn⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt ξ Ordinal.omega0_ne_zero)
    have eq : ω * β + n = ξ := hn ▸ Ordinal.div_add_mod ξ ω
    have le : ω*β ≤ ξ := by
      rw [← eq]; simpa only [add_zero] using add_le_add_left (Ordinal.zero_le (n : Ordinal.{u})) (ω*β)
    have hβ : level β ∈ a := by
      rw [← aux_omega_mul β]
      exact (lt_or_eq_of_le le).elim (fun lt => ha _ hξ (aux_mem_aux lt)) (fun h => h.symm ▸ hξ)
    rw [← eq,aux_add_nat,aux_omega_mul] at hx
    exact ⟨β,hβ,(FiniteClosure.mem_rud_iff_iter (level_transitive _)).2 ⟨n,hx⟩⟩
  choose β hβ hx using cover
  let γ := ⨆ x : a.toSet, Order.succ (β x)
  refine ⟨γ,ZFSet.ext fun z => ⟨fun hz => mem_level.2 ⟨β ⟨z,hz⟩,
    (Order.lt_succ _).trans_le (Ordinal.le_iSup (fun x : a.toSet => Order.succ (β x)) ⟨z,hz⟩),hx _⟩,?_⟩⟩
  intro hz
  obtain ⟨δ,hδ,hd⟩ := mem_level.1 hz
  obtain ⟨x,hx⟩ := Ordinal.lt_iSup_iff.1 hδ
  have hr : z ∈ rud (level (β x)) := by
    rw [← level_succ]
    exact level_mono (Order.succ_le_iff.2 hx) (level_succ δ ▸ hd)
  exact closure_least hc (a := Insert.insert (level (β x)) (level (β x))) (fun y hy =>
    (ZFSet.mem_insert_iff.1 hy).elim (fun eq => eq ▸ hβ x) (fun hz => ha _ (hβ x) hz)) hr

end SigmaOneElementary
end
end Square.Jensen
