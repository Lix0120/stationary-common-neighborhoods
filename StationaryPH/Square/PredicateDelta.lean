import StationaryPH.Square.InitialSegments
namespace Square.Jensen
open Set
universe u
noncomputable section

/-- Bounded membership formulas with an additional unary predicate. -/
inductive PredicateDelta : Type → Type 1
  | pure {ι} (φ : Delta ι) : PredicateDelta ι
  | atom {ι} (i : ι) : PredicateDelta ι
  | neg {ι} (φ : PredicateDelta ι) : PredicateDelta ι
  | conj {ι} (φ ψ : PredicateDelta ι) : PredicateDelta ι
  | all {ι} (i : ι) (φ : PredicateDelta (Option ι)) : PredicateDelta ι

namespace PredicateDelta
def eval {ι : Type} (A : Set ZFSet.{u}) : PredicateDelta ι → (ι → ZFSet.{u}) → Prop
  | .pure φ,v => φ.eval v
  | .atom i,v => v i ∈ A
  | .neg φ,v => ¬ φ.eval A v
  | .conj φ ψ,v => φ.eval A v ∧ ψ.eval A v
  | .all i φ,v => ∀ y ∈ v i, φ.eval A (env v y)

def map {ι σ : Type} (r : ι → σ) : PredicateDelta ι → PredicateDelta σ
  | .pure φ => .pure (φ.map r)
  | .atom i => .atom (r i)
  | .neg φ => .neg (φ.map r)
  | .conj φ ψ => .conj (φ.map r) (ψ.map r)
  | .all i φ => .all (r i) (φ.map (Option.map r))

theorem eval_map {ι σ : Type} (A : Set ZFSet.{u}) (r : ι → σ) (φ : PredicateDelta ι) (v : σ → ZFSet.{u}) :
    (φ.map r).eval A v ↔ φ.eval A (v ∘ r) := by
  induction φ generalizing σ with
  | pure φ => exact φ.eval_map _ _
  | atom => rfl
  | neg φ ih => exact not_congr (ih _ _)
  | conj φ ψ ih jh => exact and_congr (ih _ _) (jh _ _)
  | all i φ ih => simp only [map,eval,ih,env_comp_map,Function.comp_apply]

def ex {ι : Type} (i : ι) (φ : PredicateDelta (Option ι)) := (all i φ.neg).neg

theorem eval_ex {ι : Type} (A : Set ZFSet.{u}) (i : ι) (φ : PredicateDelta (Option ι)) (v : ι → ZFSet.{u}) :
    (ex i φ).eval A v ↔ ∃ z ∈ v i, φ.eval A (env v z) := by
  classical
  change (¬∀ z ∈ v i, ¬_) ↔ _
  simp

private def eqPair : Delta (Fin 3) :=
  (simple_eq.{u} (simple_var (0 : Fin 3)) ((Term.orderedPair (.var 1) (.var 2)).simple)).choose

private theorem eval_eqPair (z x y : ZFSet.{u}) : eqPair.{u}.eval ![z,x,y] ↔ z = ZFSet.pair x y := by
  apply ((simple_eq (simple_var (0 : Fin 3)) ((Term.orderedPair (.var 1) (.var 2)).simple)).choose_spec _).trans
  dsimp only
  rw [Term.eval_orderedPair]; rfl

private abbrev four {ι : Type} (i : ι) : Option (Option (Option (Option ι))) := some (some (some (some i)))

/-- Bounded quantification over the coordinates of a Kuratowski pair. -/
def atPair {ι : Type} (i : ι) (φ : PredicateDelta (Option (Option ι))) : PredicateDelta ι :=
  ex i (ex none (ex (some (some i)) (ex none ((pure (eqPair.{u}.map ![four i,some (some none),none])).conj
    (φ.map (fun j => j.elim none (fun k => k.elim (some (some none)) four)))))))

theorem eval_atPair {ι : Type} (A : Set ZFSet.{u}) (i : ι) (φ : PredicateDelta (Option (Option ι))) (v : ι → ZFSet.{u}) :
    (atPair.{u} i φ).eval A v ↔ ∃ x y, v i = ZFSet.pair x y ∧ φ.eval A (env (env v x) y) := by
  simp only [atPair,eval_ex]
  have e (a x b y : ZFSet.{u}) :
      ((pure (eqPair.{u}.map ![four i,some (some none),none])).conj
        (φ.map (fun j => j.elim none (fun k => k.elim (some (some none)) four)))).eval A
        (env (env (env (env v a) x) b) y) ↔ v i = ZFSet.pair x y ∧ φ.eval A (env (env v x) y) := by
    simp only [eval,Delta.eval_map,eval_map]
    have ep : env (env (env (env v a) x) b) y ∘ ![four i,some (some none),none] = ![v i,x,y] := by funext j; fin_cases j <;> rfl
    have ev : env (env (env (env v a) x) b) y ∘ (fun j : Option (Option ι) => j.elim none (fun k => k.elim (some (some none)) four)) =
        env (env v x) y := by funext j; rcases j with _ | (_ | _) <;> rfl
    rw [ep,ev,eval_eqPair]
  constructor
  · rintro ⟨a,_,x,_,b,_,y,_,h⟩
    exact ⟨x,y,(e a x b y).1 h⟩
  · rintro ⟨x,y,h,hφ⟩
    let b : ZFSet.{u} := {x,y}
    have hb : b ∈ v i := h ▸ ZFSet.mem_pair.2 (Or.inr rfl)
    exact ⟨b,hb,x,ZFSet.mem_pair.2 (Or.inl rfl),b,hb,y,ZFSet.mem_pair.2 (Or.inr rfl),(e _ _ _ _).2 ⟨h,hφ⟩⟩

end PredicateDelta
end
end Square.Jensen
