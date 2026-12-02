import StationaryPH.Square.PredicateDelta

namespace Square.Jensen
open Set Function
open Auxiliary (part part_pair)
open RudHistory (field eval_field)
open CanonicalOrder (before HasPredecessors)
universe u
noncomputable section
namespace PredicateDelta
attribute [local irreducible] CanonicalOrder.matrix Auxiliary.part

private def firstEq : Delta (Fin 2) :=
  (simple_eq.{u} (simple_var (0 : Fin 2)) ((field false (Term.var (1 : Fin 2))).simple)).choose

private theorem eval_firstEq (y z : ZFSet.{u}) : firstEq.{u}.eval ![y,z] ↔ y = part false z := by
  apply ((simple_eq (simple_var (0 : Fin 2)) ((field false (Term.var (1 : Fin 2))).simple)).choose_spec _).trans
  dsimp only; rw [eval_field]; rfl

private def eligible {ι : Type} (A : Set ZFSet.{u}) (φ : PredicateDelta (Option (Option ι))) (v : ι → ZFSet.{u}) (z : ZFSet.{u}) :=
  ∃ x w, z = ZFSet.pair x w ∧ φ.eval A (env (env v x) w)

private theorem eligible_pair {ι : Type} (A : Set ZFSet.{u}) (φ : PredicateDelta (Option (Option ι))) (v : ι → ZFSet.{u}) (y d : ZFSet.{u}) :
    eligible A φ v (ZFSet.pair y d) ↔ φ.eval A (env (env v y) d) := by
  refine ⟨?_,fun h => ⟨_,_,rfl,h⟩⟩
  rintro ⟨x,w,e,h⟩
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.1 e
  exact h

private def candidate {ι σ : Type} (φ : PredicateDelta (Option (Option ι))) (v : ι → σ) (i : σ) :=
  atPair.{u} i (φ.map (Option.map (Option.map v)))

private theorem eval_candidate {ι σ : Type} (A : Set ZFSet.{u}) (φ : PredicateDelta (Option (Option ι))) (r : ι → σ) (i : σ) (v : σ → ZFSet.{u}) :
    (candidate.{u} φ r i).eval A v ↔ eligible A φ (v ∘ r) (v i) := by
  simp only [candidate,eval_atPair,eval_map,env_comp_map]; rfl

private abbrev triple {ι : Type} (i : ι) : Option (Option (Option ι)) := some (some (some i))

/-- The bounded matrix for Jensen's Σ₁ uniformization with a unary predicate. -/
def uniformizer {ι : Type} (φ : PredicateDelta (Option (Option ι))) : PredicateDelta (Option (Option ι)) :=
  let d : Option (Option ι) := none
  let z := some (some none)
  let p := some none
  let g := none
  let y := triple (some (none : Option ι))
  let r (i : ι) := triple (some (some i))
  ex d (ex (some d) (ex (some (some d)) ((pure (firstEq.{u}.map ![y,z])).conj
    ((candidate.{u} φ r z).conj ((pure (CanonicalOrder.matrix.{u}.map ![g,z,p])).conj
      (all p (candidate.{u} φ (some ∘ r) none).neg))))))

private theorem eval_uniformizer {ι : Type} (A : Set ZFSet.{u}) (φ : PredicateDelta (Option (Option ι))) (v : ι → ZFSet.{u}) (y d : ZFSet.{u}) :
    (uniformizer.{u} φ).eval A (env (env v y) d) ↔
    ∃ z ∈ d, ∃ p ∈ d, ∃ g ∈ d, y = part false z ∧ eligible A φ v z ∧
      CanonicalOrder.matrix.{u}.eval ![g,z,p] ∧ ∀ k ∈ p, ¬eligible A φ v k := by
  simp only [uniformizer,eval_ex]
  apply exists_congr; intro z
  apply and_congr_right; intro _
  apply exists_congr; intro p
  apply and_congr_right; intro _
  apply exists_congr; intro g
  apply and_congr_right; intro _
  let σ := Option (Option (Option (Option (Option ι))))
  let w : σ → ZFSet.{u} := env (env (env (env (env v y) d) z) p) g
  have e₁ : w ∘ ![triple (some (none : Option ι)),some (some none)] = ![y,z] := by funext j; fin_cases j <;> rfl
  have e₂ : w ∘ ![none,some (some none),some none] = ![g,z,p] := by funext j; fin_cases j <;> rfl
  simp only [eval,Delta.eval_map,eval_candidate]
  change (firstEq.{u}.eval (w ∘ _) ∧ _ ∧ CanonicalOrder.matrix.{u}.eval (w ∘ _) ∧ _) ↔ _
  rw [e₁,e₂,eval_firstEq]; rfl

private theorem part_mem {α : Ordinal.{u}} {z : ZFSet.{u}} (b : Bool) (hz : z ∈ level α) : part b z ∈ level α := by
  have h := Closed.term (level_closed α) (field b (Term.var (0 : Fin 1))) ![z] (fun i => by fin_cases i; exact hz)
  rw [eval_field] at h; exact h

private theorem least_of_witness {ι : Type} (A : Set ZFSet.{u}) (φ : PredicateDelta (Option (Option ι))) (v : ι → ZFSet.{u})
    {α : Ordinal.{u}} {y d : ZFSet.{u}} (hd : d ∈ level α) (h : (uniformizer.{u} φ).eval A (env (env v y) d)) :
    ∃ z : (level α).toSet, y = part false z.1 ∧ eligible A φ v z.1 ∧
      ∀ k : (level α).toSet, eligible A φ v k.1 → ¬before k.1 z.1 := by
  obtain ⟨z,hz,p,_,g,hg,ey,hφ,mat,hall⟩ := (eval_uniformizer _ _ _ _ _).1 h
  let zz : (level α).toSet := ⟨z,level_transitive α _ hd hz⟩
  have hp := (CanonicalOrder.predecessors_iff zz.2).1 ⟨g,level_transitive α _ hd hg,mat⟩
  exact ⟨zz,ey,hφ,fun k hk lt => hall k.1 ((hp k.1).2 lt) hk⟩

/-- Jensen, Lemma 2.7. A single Σ₁ formula uniformizes the given Σ₁ relation
over (Jα,A), in particular for every amenable predicate A. -/
theorem uniformize {ι : Type} (φ : PredicateDelta (Option (Option ι))) (A : Set ZFSet.{u}) (α : Ordinal.{u}) (v : ι → (level α).toSet) :
    (∀ y : (level α).toSet, (∃ d : (level α).toSet, (uniformizer.{u} φ).eval A (env (env (fun i => (v i).1) y.1) d.1)) →
      ∃ w : (level α).toSet, φ.eval A (env (env (fun i => (v i).1) y.1) w.1)) ∧
    ((∃ y w : (level α).toSet, φ.eval A (env (env (fun i => (v i).1) y.1) w.1)) →
      ∃! y : (level α).toSet, ∃ d : (level α).toSet, (uniformizer.{u} φ).eval A (env (env (fun i => (v i).1) y.1) d.1)) := by
  let w (i) := (v i).1
  let R := fun x y : (level α).toSet => before x.1 y.1
  letI : IsWellOrder _ R := CanonicalOrder.wellOrder α
  constructor
  · rintro y ⟨d,hd⟩
    obtain ⟨z,hy,⟨x,t,eq,hφ⟩,_⟩ := least_of_witness A φ w d.2 hd
    have ht := part_mem true z.2
    rw [eq,part_pair] at ht
    rw [eq,part_pair] at hy
    exact ⟨⟨t,ht⟩,hy.symm ▸ hφ⟩
  · rintro ⟨y,t,h⟩
    let s : Set (level α).toSet := {z | eligible A φ w z.1}
    have n : s.Nonempty := ⟨⟨ZFSet.pair y.1 t.1,Closed.pairCode (level_closed _) y.2 t.2⟩,(eligible_pair _ _ _ _ _).2 h⟩
    obtain ⟨z,hz,least⟩ := (IsWellFounded.wf (r := R)).has_min s n
    obtain ⟨p,hp,pred⟩ := CanonicalOrder.predecessors_mem z.2
    obtain ⟨g,hg,mat⟩ := (CanonicalOrder.predecessors_iff z.2).2 pred
    let d : ZFSet.{u} := Insert.insert z.1 ({p,g} : ZFSet)
    have hpg : ({p,g} : ZFSet) ∈ level α := level_closed α (.pair (0 : Fin 2) 1) ![p,g] (by intro i; fin_cases i <;> assumption)
    have hd : d ∈ level α := Closed.insert (level_closed _) z.2 hpg
    refine ⟨⟨part false z.1,part_mem false z.2⟩,⟨⟨d,hd⟩,(eval_uniformizer _ _ _ _ _).2
      ⟨z.1,ZFSet.mem_insert _ _,p,ZFSet.mem_insert_iff.2 (Or.inr (ZFSet.mem_pair.2 (Or.inl rfl))),
        g,ZFSet.mem_insert_iff.2 (Or.inr (ZFSet.mem_pair.2 (Or.inr rfl))),rfl,hz,mat,
        fun k hk h => least ⟨k,level_transitive α _ hp hk⟩ h ((pred k).1 hk)⟩⟩,?_⟩
    rintro b ⟨f,hf⟩
    obtain ⟨z',hy,hz',least'⟩ := least_of_witness A φ w f.2 hf
    rcases trichotomous_of R z' z with lt | e | lt
    · exact False.elim (least z' hz' lt)
    · exact Subtype.ext (hy.trans (congrArg (fun j : (level α).toSet => part false j.1) e))
    · exact False.elim (least' z hz lt)

end PredicateDelta
end
end Square.Jensen
