import StationaryPH.Square.FiniteIndices
import StationaryPH.Square.AmenableUniformization

namespace Square.Jensen
open Set Extraction.InternalSets Forcing.SetFormula
universe u
noncomputable section
namespace Skolem
open Term

private def insertT {ι : Type} (x d : Term ι) : Term ι := (Term.pair d x.singleton).sUnion

private theorem eval_insertT {ι : Type} (x d : Term ι) (v : ι → ZFSet.{u}) :
    (insertT x d).eval v = Insert.insert (x.eval v) (d.eval v) := by
  apply ZFSet.ext; intro z
  simp only [insertT,Term.eval_sUnion,Term.eval,ZFSet.mem_sUnion,ZFSet.mem_pair,eval_singleton,ZFSet.mem_insert_iff,ZFSet.mem_singleton]
  exact ⟨fun ⟨a,e,h⟩ => e.elim (fun e => Or.inr (e ▸ h)) (fun e => Or.inl (ZFSet.mem_singleton.1 (e ▸ h))),
    fun h => h.elim (fun e => ⟨_,Or.inr rfl,ZFSet.mem_singleton.2 e⟩) (fun hz => ⟨_,Or.inl rfl,hz⟩)⟩

private def graphTerm {ι : Type} (d : Term ι) : {n : ℕ} → (Fin n → Term ι) → Term ι
  | 0, _ => d.empty
  | _+1, f => insertT (f 0) (graphTerm d (fun i => f i.succ))

private theorem eval_graphTerm {ι : Type} (d : Term ι) {n : ℕ} (f : Fin n → Term ι) (v : ι → ZFSet.{u}) :
    (graphTerm d f).eval v = ZFSet.range (fun i => (f i).eval v) := by
  induction n with
  | zero =>
    apply ZFSet.ext; intro z; simp only [graphTerm,eval_empty,ZFSet.not_mem_empty,ZFSet.mem_range,false_iff,not_exists]
    exact fun ⟨i,_⟩ => i.elim0
  | succ n ih =>
    rw [graphTerm,eval_insertT,ih]
    apply ZFSet.ext; intro z; simp only [ZFSet.mem_insert_iff,ZFSet.mem_range]
    constructor
    · rintro (rfl | ⟨i,rfl⟩)
      · exact ⟨0,rfl⟩
      · exact ⟨i.succ,rfl⟩
    · rintro ⟨i,rfl⟩
      induction i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ i => exact Or.inr ⟨i,rfl⟩

private def assignT {ι : Type} {n : ℕ} (d : Term ι) (f : Fin n → Term ι) :=
  graphTerm d (fun i => (Expression.natTerm d (i.val+1)).orderedPair (f i))

private theorem eval_assignT {ι : Type} {n : ℕ} (d : Term ι) (f : Fin n → Term ι) (v : ι → ZFSet.{u}) :
    (assignT d f).eval v = Satisfaction.assignment (fun i => (f i).eval v) := by
  simp only [assignT,eval_graphTerm,Term.eval_orderedPair,Expression.eval_natTerm]; rfl

private theorem bAssign : Bounded (fun v : Fin 4 → ZFSet.{u} => v 0 = Satisfaction.assignment ![v 1,v 2,v 3]) := by
  let args : Fin 3 → Term (Fin 4) := ![.var 1,.var 2,.var 3]
  refine (simple_eq (simple_var (0 : Fin 4)) (assignT (.var 0) args).simple).congr fun v => ?_
  rw [eval_assignT]
  have e : (fun i => (args i).eval v) = ![v 1,v 2,v 3] := by funext i; fin_cases i <;> rfl
  rw [e]

private abbrev five {ι : Type} (i : ι) : Option (Option (Option (Option (Option ι)))) := some (some (some (some (some i))))

/-- A bounded matrix for a universal Σ₁ relation with numerical indices. -/
def universal : PredicateDelta (Option (Option (Fin 2))) :=
  let d : Option (Option (Fin 2)) := none
  let C := some (some (some (some none)))
  let h := some (some (some none))
  let z := some (some none)
  let t := some none
  let a := none
  let n := five (some (some (0 : Fin 2)))
  let x := five (some (some (1 : Fin 2)))
  let y := five (some (none : Option (Fin 2)))
  let χ := (PredicateDelta.pure (FiniteIndex.matrix.{u}.map ![h,n,C])).conj
    ((PredicateDelta.pure (bAssign.{u}.choose.map ![a,z,y,x])).conj (Satisfaction.matrix.{u}.map ![t,C,a]))
  PredicateDelta.ex d (PredicateDelta.ex (some d) (PredicateDelta.ex (some (some d))
    (PredicateDelta.ex (some (some (some d))) (PredicateDelta.ex (some (some (some (some d)))) χ))))

private theorem eval_universal (A : Set ZFSet.{u}) (n x y d : ZFSet.{u}) :
    universal.{u}.eval A (env (env ![n,x] y) d) ↔
    ∃ C ∈ d, ∃ h ∈ d, ∃ z ∈ d, ∃ t ∈ d, ∃ a ∈ d, FiniteIndex.matrix.{u}.eval ![h,n,C] ∧
      a = Satisfaction.assignment ![z,y,x] ∧ Satisfaction.matrix.{u}.eval A ![t,C,a] := by
  simp only [universal,PredicateDelta.eval_ex]
  apply exists_congr; intro C; apply and_congr_right; intro _
  apply exists_congr; intro h; apply and_congr_right; intro _
  apply exists_congr; intro z; apply and_congr_right; intro _
  apply exists_congr; intro t; apply and_congr_right; intro _
  apply exists_congr; intro a; apply and_congr_right; intro _
  let w := env (env (env (env (env (env (env ![n,x] y) d) C) h) z) t) a
  have e1 : w ∘ ![some (some (some none)),five (some (some (0 : Fin 2))),some (some (some (some none)))] = ![h,n,C] := by funext i; fin_cases i <;> rfl
  have e2 : w ∘ ![none,some (some none),five (some (none : Option (Fin 2))),five (some (some (1 : Fin 2)))] = ![a,z,y,x] := by funext i; fin_cases i <;> rfl
  have e3 : w ∘ ![some none,some (some (some (some none))),none] = ![t,C,a] := by funext i; fin_cases i <;> rfl
  simp only [PredicateDelta.eval,PredicateDelta.eval_map,Delta.eval_map]
  rw [e1,e2,e3]
  exact and_congr_right' (and_congr (bAssign.choose_spec _) Iff.rfl)

private theorem code_level_one (φ : PredicateDelta (Fin 3)) : Satisfaction.code.{u} φ ∈ level 1 :=
  Satisfaction.code_mem (level_closed 1) ⟨level 0,level_mem_level (show (0 : Ordinal.{u}) < 1 from zero_lt_one)⟩ φ

/-- Every Σ₁ membership formula with a unary predicate has a natural index in
the same universal Σ₁ formula over all amenable (Jα,A). -/
theorem universal_index (φ : PredicateDelta (Fin 3)) : ∃ n : ℕ,
    ∀ (α : Ordinal.{u}) (A : Set ZFSet.{u}), Amenable (level α).toSet A → ∀ x y : (level α).toSet,
      (∃ d : (level α).toSet, universal.{u}.eval A (env (env ![natCode n,x.1] y.1) d.1)) ↔
      ∃ z : (level α).toSet, φ.eval A ![z.1,y.1,x.1] := by
  let C := Satisfaction.code.{u} φ
  obtain ⟨n,hi⟩ := FiniteIndex.exists_index (code_level_one.{u} φ)
  refine ⟨n,?_⟩
  intro α A am x y
  have hα : 0 < α := by
    apply lt_of_le_of_ne (Ordinal.zero_le _); rintro rfl
    have h : x.1 ∈ level 0 := x.2
    exact ZFSet.not_mem_empty _ (by simpa only [level_zero] using h)
  have one : (1 : Ordinal.{u}) ≤ α := by simpa using (Order.succ_le_iff.2 hα : Order.succ 0 ≤ α)
  have hC : C ∈ level α := level_mono one (code_level_one φ)
  have tr : Transitive (level α).toSet := fun {_ _} h hz => level_transitive α _ h hz
  have hargs (z : (level α).toSet) (i : Fin 3) : ![z.1,y.1,x.1] i ∈ level α := by fin_cases i <;> first | exact z.2 | exact y.2 | exact x.2
  have truth (z : (level α).toSet) := Satisfaction.truth tr (level_closed α) ⟨x.1,x.2⟩ am φ ![z.1,y.1,x.1] (hargs z)
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨c,hc,h,hh,z,hz,t,ht,_,_,m,rfl,yes⟩ := (eval_universal _ _ _ _ _).1 hd
    have ec := FiniteIndex.unique (tr d.2 hc) hC ((FiniteIndex.index_iff (tr d.2 hc) n).1 ⟨h,tr d.2 hh,m⟩) hi
    let zz : (level α).toSet := ⟨z,tr d.2 hz⟩
    rw [ec] at yes
    exact ⟨zz,(truth zz).1 ⟨t,tr d.2 ht,yes⟩⟩
  · rintro ⟨z,hz⟩
    obtain ⟨t,ht,sat⟩ := (truth z).2 hz
    obtain ⟨h,hh,eq⟩ := (FiniteIndex.index_iff hC n).2 hi
    let a := Satisfaction.assignment ![z.1,y.1,x.1]
    have ha : a ∈ level α := Satisfaction.assignment_mem (level_closed _) ⟨x.1,x.2⟩ _ (hargs z)
    let f : Fin 5 → ZFSet.{u} := ![C,h,z.1,t,a]
    have hf (i : Fin 5) : f i ∈ level α := by fin_cases i <;> first | assumption | exact z.2
    have mem (i : Fin 5) : f i ∈ ZFSet.range f := ZFSet.mem_range.2 ⟨i,rfl⟩
    refine ⟨⟨ZFSet.range f,Satisfaction.range_fin_mem (level_closed _) ⟨x.1,x.2⟩ f hf⟩,(eval_universal _ _ _ _ _).2 ?_⟩
    exact ⟨C,mem 0,h,mem 1,z.1,mem 2,t,mem 3,a,mem 4,eq,rfl,sat⟩

end Skolem
end
end Square.Jensen
