import StationaryPH.Square.Amenability

namespace Square.Jensen
open Set Function Extraction.InternalSets
universe u
noncomputable section
namespace Projection

private theorem uniform {ι : Type} {R : SigmaDef.Pred.{u} (Option ι)} (h : SigmaDef R) :
    ∃ F : SigmaDef.Pred.{u} (Option ι), SigmaDef F ∧ ∀ α A (p : ι → (level α).toSet),
      (∀ y, F α A (add p y) → R α A (add p y)) ∧
      ((∃ y, R α A (add p y)) → ∃! y, F α A (add p y)) := by
  obtain ⟨φ,hφ⟩ := h
  let F : SigmaDef.Pred.{u} (Option ι) := fun α A v => ∃ d : (level α).toSet,
    (PredicateDelta.uniformizer.{u} φ).eval A (env (fun i => (v i).1) d.1)
  refine ⟨F,⟨PredicateDelta.uniformizer.{u} φ,fun _ _ _ _ => Iff.rfl⟩,fun α A p => ?_⟩
  have H := PredicateDelta.uniformize φ A α p
  have e (y : (level α).toSet) : (fun i => (add p y i).1) = env (fun i => (p i).1) y.1 := by
    funext i; cases i <;> rfl
  have alt (y : (level α).toSet) : F α A (add p y) ↔
      ∃ d : (level α).toSet, (PredicateDelta.uniformizer.{u} φ).eval A (env (env (fun i => (p i).1) y.1) d.1) := by
    change (∃ d : (level α).toSet, _ ) ↔ _; simp only [e]
  have orig (y : (level α).toSet) := hφ α A ⟨y.1,y.2⟩ (add p y)
  simp only [e] at orig
  constructor
  · exact fun y hy => (orig y).1 (H.1 y ((alt y).1 hy))
  · rintro ⟨y,hy⟩
    obtain ⟨z,hz,uniq⟩ := H.2 ⟨y,(orig y).2 hy⟩
    exact ⟨z,(alt z).2 hz,fun w hw => uniq w ((alt w).1 hw)⟩

private def label {a : ZFSet.{u}} : Option a.toSet → ZFSet.{u} :=
  fun i => i.elim ∅ (fun x => {x.1})

private theorem label_injective (a : ZFSet.{u}) : Injective (label (a := a)) := by
  intro i j e; rcases i with _|i <;> rcases j with _|j
  · rfl
  · change ∅ = {j.1} at e
    exact False.elim (ZFSet.not_mem_empty j.1 (e.symm ▸ ZFSet.mem_singleton.2 rfl))
  · change {i.1} = ∅ at e
    exact False.elim (ZFSet.not_mem_empty i.1 (e ▸ ZFSet.mem_singleton.2 rfl))
  · change {i.1} = ({j.1} : ZFSet) at e
    exact congrArg some (Subtype.ext (ZFSet.mem_singleton.1 (e ▸ ZFSet.mem_singleton.2 rfl)))

private instance smallLabels (a : ZFSet.{u}) : Small.{u} (Option a.toSet) := by
  let f (i : Option a.toSet) : a.powerset.toSet := ⟨label i,ZFSet.mem_powerset.2 (by
    intro z hz
    cases i with
    | none => exact (ZFSet.not_mem_empty _ hz).elim
    | some x => exact (ZFSet.mem_singleton.1 hz) ▸ x.2)⟩
  exact small_of_injective (show Injective f from fun _ _ e => label_injective a (congrArg Subtype.val e))

private def assignment (a : ZFSet.{u}) := graph (label (a := a)) (fun i => i.elim a Subtype.val)

private theorem assignment_mem {α : Ordinal.{u}} {a : ZFSet.{u}} (ha : a ∈ level α) : assignment a ∈ level α := by
  let d : Term (Fin 1) := .var 0
  let image := d.image (Term.bound.singleton.orderedPair Term.bound)
  have hm : image.eval ![a] ∈ level α := Closed.term (level_closed _) image ![a] (fun i => by fin_cases i; exact ha)
  have hn : ∅ ∈ level α := Expression.natCode_mem_closed (level_closed _) ⟨a,ha⟩ 0
  have hin : Insert.insert (ZFSet.pair ∅ a) (image.eval ![a]) ∈ level α := Closed.insert (level_closed α) (Closed.pairCode (level_closed α) hn ha) hm
  suffices e : assignment a = Insert.insert (ZFSet.pair ∅ a) (image.eval ![a]) from e ▸ hin
  apply ZFSet.ext; intro p
  simp only [assignment,graph,ZFSet.mem_range,ZFSet.mem_insert_iff,image,Term.eval_image,Term.eval_orderedPair,Term.eval_singleton]
  constructor
  · rintro ⟨(_|x),rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨x,rfl⟩
  · rintro (rfl|⟨x,rfl⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some x,rfl⟩

/-- At the successor of a nonzero J-level, a partial Σ₁ function on Jγ
maps onto J_(γ+1). The input codes a finite rudimentary expression. -/
theorem successor_bounded_surjection {γ : Ordinal.{u}} (nz : 0 < γ) :
    BoundedSurjection (Order.succ γ) := by
  let α := Order.succ γ
  let a := level γ
  let V := Option (Option (Fin 1))
  let r : Fin 4 → Option V := ![some (some (some 0)),none,some (some none),some none]
  let R : SigmaDef.Pred.{u} V := fun δ _ v => ∃ h : (level δ).toSet,
    Expression.valueMatrix.{u}.eval ![(v (some (some 0))).1,h.1,(v (some none)).1,(v none).1]
  have hR : SigmaDef R := by
    refine ⟨.pure (Expression.valueMatrix.{u}.map r),fun δ A _ v => exists_congr fun h => ?_⟩
    change (Expression.valueMatrix.map r).eval _ ↔ _
    rw [Delta.eval_map]
    have er : env (fun i => (v i).1) h.1 ∘ r = ![(v (some (some 0))).1,h.1,(v (some none)).1,(v none).1] := by
      funext i; fin_cases i <;> rfl
    rw [er]
  obtain ⟨F,hF,chooses⟩ := uniform hR
  have ha : a ∈ level α := level_mem_level (Order.lt_succ γ)
  let g : (level α).toSet := ⟨assignment a,assignment_mem ha⟩
  let p : Fin 1 → (level α).toSet := fun _ => g
  have nw : a.toSet.Nonempty := ⟨level 0,level_mem_level nz⟩
  have incl : a ⊆ level α := level_mono (Order.le_succ γ)
  have hl (i : Option a.toSet) : label i ∈ a := by
    cases i with
    | none => exact Expression.natCode_mem_closed (level_closed γ) nw 0
    | some x =>
      have h := Closed.term (level_closed γ) (Term.var (0 : Fin 1)).singleton ![x.1] (fun i => by fin_cases i; exact x.2)
      simpa only [Term.eval_singleton] using h
  let w (i : Option a.toSet) := i.elim a Subtype.val
  have hw (i : Option a.toSet) : w i ∈ level α := by cases i with
    | none => exact ha
    | some x => exact incl x.2
  have val (i : Option a.toSet) : valueAt (assignment a) (label i) = w i :=
    valueAt_graph (label_injective a) i
  refine ⟨1,F,hF,p,⟨a,ha⟩,?_,?_⟩
  · intro x y z _ hy hz
    have H := chooses α ∅ (add p x)
    exact (H.2 ⟨y,H.1 y hy⟩).unique hy hz
  · intro y
    obtain ⟨t,et⟩ := Expression.mem_rud.1 (show y.1 ∈ rud a from level_succ γ ▸ y.2)
    have hcode : t.material label ∈ a := Expression.material_mem (level_closed γ) nw label hl t
    let c : (level α).toSet := ⟨t.material label,incl hcode⟩
    have eval (z : (level α).toSet) : R α ∅ (add (add p c) z) ↔ t.eval w = z.1 := by
      apply Iff.trans _ (Expression.eval_iff_certificate (level_closed α) ⟨a,ha⟩ label w (fun i => incl (hl i)) hw (assignment a) val t z.1)
      apply Iff.trans _ (exists_congr fun h => and_congr_right' (Expression.eval_valueMatrix (assignment a) h (t.material label) z.1))
      exact ⟨fun ⟨k,hk⟩ => ⟨k.1,k.2,hk⟩,fun ⟨k,hk,h⟩ => ⟨⟨k,hk⟩,h⟩⟩
    have H := chooses α ∅ (add p c)
    obtain ⟨b,hb,_⟩ := H.2 ⟨y,(eval y).2 et⟩
    have e : b = y := Subtype.ext (((eval b).1 (H.1 b hb)).symm.trans et)
    exact ⟨c,hcode,e ▸ hb⟩

end Projection
end
end Square.Jensen
