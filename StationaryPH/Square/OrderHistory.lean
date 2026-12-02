import StationaryPH.Square.RudimentaryHistory
import StationaryPH.Square.ConstructibleOrder

namespace Square.Jensen.Auxiliary
open Set Forcing Forcing.SetFormula FirstOrder Term FiniteClosure
open Constructible (ordinal mem_ordinal)
open RudHistory (field eval_field)
open scoped Ordinal
universe u
noncomputable section

private def updateTerm (b : Bool) {ι : Type} (s : Term ι) : Term ι :=
  if b then orderTerm.{u}.substitute ![field true s,field false s]
  else stepTerm.substitute (fun _ => field false s)

private def update (b : Bool) (s : ZFSet.{u}) := if b then extendOrder (part true s) (part false s) else step (part false s)

private theorem eval_update {ι : Type} (b : Bool) (s : Term ι) (v : ι → ZFSet.{u}) :
    (updateTerm.{u} b s).eval v = update b (s.eval v) := by
  cases b
  · apply (eval_substitute _ _ _).trans
    apply congrArg stepTerm.eval
    funext i; fin_cases i; exact eval_field _ _ _
  · apply (eval_substitute _ _ _).trans
    apply congrArg orderTerm.eval
    funext i; fin_cases i <;> exact eval_field _ _ _

private def unionTerm (b : Bool) : Term (Fin 2) :=
  .union (.var 0) (.union ((field false Term.bound).one.inter ((field false Term.bound).testMem (Term.var (some 1))))
    ((updateTerm.{u} b (field true Term.bound)).lift))

private theorem mem_union {g i z : ZFSet.{u}} (b : Bool) : z ∈ (unionTerm.{u} b).eval ![g,i] ↔
    ∃ p ∈ g, part false p ∈ i ∧ z ∈ update b (part true p) := by
  simp only [unionTerm,Term.mem_eval_union,Term.mem_inter,Term.eval_one,ZFSet.mem_singleton,Term.eval_lift]
  change (∃ p ∈ g, ∃ y, (y = ∅ ∧ y ∈ ((field false Term.bound).testMem (.var (some 1))).eval (env ![g,i] p)) ∧
    z ∈ (updateTerm.{u} b (field true Term.bound)).eval (env ![g,i] p)) ↔ _
  simp only [eval_update,eval_field,Term.bound,Term.eval]
  constructor
  · rintro ⟨p,hp,y,⟨rfl,h⟩,hz⟩
    exact ⟨p,hp,(Term.mem_testMem _ _ _).1 h,hz⟩
  · rintro ⟨p,hp,h,hz⟩
    exact ⟨p,hp,∅,⟨rfl,(Term.mem_testMem _ _ _).2 (by rw [eval_field]; exact h)⟩,hz⟩

private def component (b : Bool) (ξ : Ordinal.{u}) := if b then order ξ else aux ξ
private def state (ξ : Ordinal.{u}) := ZFSet.pair (aux ξ) (order ξ)

private theorem update_state (b : Bool) (ξ : Ordinal.{u}) : update b (state ξ) = component b (Order.succ ξ) := by
  cases b <;> simp [update,state,component,part_pair,order_succ,aux_succ]

private theorem mono_component (b : Bool) {ξ θ : Ordinal.{u}} (le : ξ ≤ θ) : component b ξ ⊆ component b θ := by
  cases b
  · exact aux_mono le
  · exact order_mono le

private theorem mem_component (b : Bool) {θ : Ordinal.{u}} {z : ZFSet.{u}} :
    z ∈ component b θ ↔ ∃ ξ < θ, z ∈ update b (state ξ) := by
  simp only [update_state]
  refine ⟨?_,fun ⟨ξ,h,hz⟩ => mono_component b (Order.succ_le_iff.2 h) hz⟩
  induction θ using Ordinal.limitRecOn with
  | H₁ => cases b <;> simp [component,aux_zero,order_zero]
  | H₂ θ _ => exact fun h => ⟨θ,Order.lt_succ _,h⟩
  | H₃ θ lim _ =>
    intro hz
    have e : ∃ i < θ, z ∈ component b i := by
      cases b
      · exact (mem_aux_limit lim).1 hz
      · exact (mem_order_limit lim).1 hz
    obtain ⟨i,hi,hz⟩ := e
    exact ⟨i,hi,mono_component b (Order.le_succ i) hz⟩

private theorem recover {θ : Ordinal.{u}} {g : ZFSet.{u}} (b : Bool)
    (dom : ∀ i < θ, ∃ p ∈ g, part false p = ordinal i)
    (eq : ∀ i < θ, ∀ p ∈ g, part false p = ordinal i → part true p = state i) :
    (unionTerm.{u} b).eval ![g,ordinal θ] = component b θ := by
  apply ZFSet.ext; intro z
  rw [mem_union,mem_component]
  constructor
  · rintro ⟨p,hp,hi,hz⟩
    obtain ⟨i,lt,he⟩ := mem_ordinal.1 hi
    exact ⟨i,lt,eq i lt p hp he.symm ▸ hz⟩
  · rintro ⟨i,lt,hz⟩
    obtain ⟨p,hp,he⟩ := dom i lt
    exact ⟨p,hp,he.symm ▸ mem_ordinal.2 ⟨i,lt,rfl⟩,(eq i lt p hp he).symm ▸ hz⟩

/-- The single recurrence for the pair (Sξ, <ξ). -/
def orderHistory : RudHistory.{u} where
  state := state
  term := orderedPair (unionTerm.{u} false) (unionTerm.{u} true)
  recovers dom eq := (eval_orderedPair _ _ _).trans (congrArg₂ ZFSet.pair (recover false dom eq) (recover true dom eq))

theorem order_mem {α ξ : Ordinal.{u}} (lt : ξ < ω * α) : order ξ ∈ level α := by
  have h : ZFSet.pair (aux ξ) (order ξ) ∈ level α := by
    simpa only [orderHistory,state] using orderHistory.state_mem lt
  have t := level_transitive α _ h (show ({aux ξ,order ξ} : ZFSet) ∈ ZFSet.pair (aux ξ) (order ξ) from ZFSet.mem_pair.2 (Or.inr rfl))
  exact level_transitive α _ t (ZFSet.mem_pair.2 (Or.inr rfl))

/-- Jensen, Lemma 2.4. A single existential over a bounded matrix defines (Sξ, <ξ) over Jα. -/
theorem realize_orderHistory {α ξ : Ordinal.{u}} {ι : Type} (ρ : ι → (level α).toSet) (i y : ι)
    (hi : (ρ i).1 = ordinal ξ) : (orderHistory.{u}.formula i y).Realize ρ ↔ (ρ y).1 = ZFSet.pair (aux ξ) (order ξ) :=
  orderHistory.realize_in_level ρ i y hi

end
end Square.Jensen.Auxiliary
