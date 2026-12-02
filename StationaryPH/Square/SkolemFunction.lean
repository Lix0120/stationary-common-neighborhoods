import StationaryPH.Square.SkolemUniversal

namespace Square.Jensen.Skolem
open Set Extraction.InternalSets
universe u
noncomputable section

/-- The parameter-free Σ₁ graph of Jensen's canonical partial Skolem function. -/
def matrix : PredicateDelta (Option (Option (Fin 2))) := PredicateDelta.uniformizer.{u} universal.{u}

def graph (A : Set ZFSet.{u}) (α : Ordinal.{u}) (n : ℕ) (x y : (level α).toSet) : Prop :=
  ∃ d : (level α).toSet, matrix.{u}.eval A (env (env ![natCode n,x.1] y.1) d.1)

private theorem smaller (A : Set ZFSet.{u}) (α : Ordinal.{u}) (n : ℕ) (x y : (level α).toSet)
    (h : graph A α n x y) : ∃ d : (level α).toSet, universal.{u}.eval A (env (env ![natCode n,x.1] y.1) d.1) := by
  let nw : (level α).toSet.Nonempty := ⟨x.1,x.2⟩
  let u : Fin 2 → (level α).toSet := ![⟨natCode n,Expression.natCode_mem_closed (level_closed _) nw n⟩,x]
  have H := PredicateDelta.uniformize universal.{u} A α u
  have e : (fun i => (u i).1) = ![natCode n,x.1] := by funext i; fin_cases i <;> rfl
  rw [e] at H
  exact H.1 y h

private theorem existsUnique_of_universal (A : Set ZFSet.{u}) (α : Ordinal.{u}) (n : ℕ) (x : (level α).toSet)
    (h : ∃ y d : (level α).toSet, universal.{u}.eval A (env (env ![natCode n,x.1] y.1) d.1)) :
    ∃! y : (level α).toSet, graph A α n x y := by
  let nw : (level α).toSet.Nonempty := ⟨x.1,x.2⟩
  let u : Fin 2 → (level α).toSet := ![⟨natCode n,Expression.natCode_mem_closed (level_closed _) nw n⟩,x]
  have H := PredicateDelta.uniformize universal.{u} A α u
  have e : (fun i => (u i).1) = ![natCode n,x.1] := by funext i; fin_cases i <;> rfl
  rw [e] at H
  exact H.2 h

theorem singleValued {A : Set ZFSet.{u}} {α : Ordinal.{u}} {n : ℕ} {x y z : (level α).toSet}
    (hy : graph A α n x y) (hz : graph A α n x z) : y = z :=
  (existsUnique_of_universal A α n x ⟨y,smaller _ _ _ _ _ hy⟩).unique hy hz

open Classical in
def value (A : Set ZFSet.{u}) (α : Ordinal.{u}) (n : ℕ) (x : (level α).toSet) : Option (level α).toSet :=
  if h : ∃ y, graph A α n x y then some h.choose else none

theorem value_eq_some {A : Set ZFSet.{u}} {α : Ordinal.{u}} {n : ℕ} {x y : (level α).toSet} :
    value A α n x = some y ↔ graph A α n x y := by
  classical
  by_cases h : ∃ z, graph A α n x z
  · simp only [value,dif_pos h,Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec,fun hy => singleValued h.choose_spec hy⟩
  · simp only [value,dif_neg h,reduceCtorEq,false_iff]
    exact fun hy => h ⟨y,hy⟩

/-- Jensen, Lemma 2.8. Every nonempty Σ₁ section over an amenable (Jα,A) has
a witness h(i,x), with one index i for all α, A and parameters x. -/
theorem skolem (φ : PredicateDelta (Fin 3)) : ∃ i : ℕ, ∀ (α : Ordinal.{u}) (A : Set ZFSet.{u}),
    Amenable (level α).toSet A → ∀ x : (level α).toSet,
      (∃ y z : (level α).toSet, φ.eval A ![z.1,y.1,x.1]) →
        ∃ y : (level α).toSet, value A α i x = some y ∧ ∃ z : (level α).toSet, φ.eval A ![z.1,y.1,x.1] := by
  obtain ⟨i,idx⟩ := universal_index.{u} φ
  refine ⟨i,?_⟩
  rintro α A am x ⟨y,z,hy⟩
  obtain ⟨a,ha,_⟩ := existsUnique_of_universal A α i x ⟨y,(idx α A am x y).2 ⟨z,hy⟩⟩
  exact ⟨a,value_eq_some.2 ha,(idx α A am x a).1 (smaller _ _ _ _ _ ha)⟩

end
end Square.Jensen.Skolem
