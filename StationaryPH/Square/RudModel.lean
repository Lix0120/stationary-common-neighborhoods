import StationaryPH.Square.LModel
import StationaryPH.Square.RudDef

namespace Square.Jensen
open Set Forcing Forcing.SetFormula FirstOrder
universe u
noncomputable section

/-- A bounded set-theoretic formula, with its usual first-order syntax. -/
def Delta.formula {α β : Type} (r : α → β) : Delta α → Fml β
  | .mem i j => isMem (r i) (r j)
  | .neg φ => (φ.formula r).not
  | .conj φ ψ => φ.formula r ⊓ ψ.formula r
  | .all i φ => allIn (r i) (fun l t => φ.formula (fun j => j.elim t (l ∘ r)))

theorem Delta.absolute {W : Set ZFSet.{u}} (hw : Transitive W) {α β : Type}
    (r : α → β) (φ : Delta α) (p : β → W) :
    (φ.formula r).Realize p ↔ φ.eval (fun i => (p (r i)).1) := by
  induction φ generalizing β with
  | mem i j => exact realize_isMem _ _ _
  | neg φ ih => exact not_congr (ih r p)
  | conj φ ψ ih jh => simpa only [Delta.formula,Delta.eval,Language.Formula.realize_inf] using and_congr (ih r p) (jh r p)
  | all i φ ih =>
    rw [Delta.formula,realize_allIn hw]
    refine forall_congr' fun z => forall_congr' fun hz => ?_
    have h := ih (fun j => j.elim (Sum.inr ()) (Sum.inl ∘ r)) (extend p ⟨z,hw (p (r i)).2 hz⟩)
    apply h.trans
    apply iff_of_eq; apply congrArg φ.eval
    funext j; cases j <;> rfl

/-- Every transitive ZF⁻ model with Collection is closed under rudimentary functions. -/
theorem closed_of_zfMinus {W : Set ZFSet.{u}} (hw : ZFMinus W) : Closed W := by
  intro n g v hv
  induction g with
  | proj i => exact hv i
  | diff i j =>
    change v i \ v j ∈ W
    have h := hw.toSeparation.sep_mem hw.transitive (isMem (Sum.inl ()) (Sum.inr ()) |>.not)
      (fun _ => (⟨v j,hv j⟩ : W)) (hv i) (fun z => z ∉ v j) (fun z _ => by simp)
    have eq : (v i).sep (fun z => z ∉ v j) = v i \ v j := by apply ZFSet.ext; intro z; rw [ZFSet.mem_sep,ZFSet.mem_diff]
    exact eq ▸ h
  | pair i j => exact hw.pair_mem (hv i) (hv j)
  | comp g h hg hh => exact hg _ fun i => hh i v hv
  | @union n g ih =>
    let a : W := ⟨v 0,hv 0⟩
    let p (i : Fin n) : W := ⟨v i.succ,hv i.succ⟩
    let f (z : a.1.toSet) : W := ⟨g.eval (Fin.cons z.1 (Fin.tail v)),
      ih _ (Fin.forall_fin_succ.2 ⟨hw.transitive a.2 z.2,fun i => hv i.succ⟩)⟩
    let r : Fin (n+1) → Unit ⊕ (Unit ⊕ Fin n) := Fin.cons (Sum.inl ()) (fun i => Sum.inr (Sum.inr i))
    obtain ⟨φ,hφ⟩ := simple_eq (simple_var (Sum.inr (Sum.inl ()))) (g.simple.map r)
    apply hw.union_mem
    apply replacement hw.transitive hw.toSeparation hw.toCollection (φ.formula id) p a f
    intro z y
    let q := Sum.elim (fun _ : Unit => (⟨z.1,hw.transitive a.2 z.2⟩ : W)) (Sum.elim (fun _ : Unit => y) p)
    have H := (φ.absolute hw.transitive id q).trans (hφ (fun i => (q i).1))
    change _ ↔ y = f z
    apply H.trans
    have e : (fun j => (q j).1) ∘ r = Fin.cons z.1 (Fin.tail v) := by
      funext i; induction i using Fin.cases <;> rfl
    change (y.1 = g.eval ((fun j => (q j).1) ∘ r)) ↔ y = f z
    rw [e]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

theorem rud_subset_model {W : Set ZFSet.{u}} (hw : ZFMinus W) {a : ZFSet.{u}} (ha : a ∈ W) :
    (rud a).toSet ⊆ W := by
  apply closure_least (closed_of_zfMinus hw)
  intro z hz
  exact (ZFSet.mem_insert_iff.1 hz).elim (fun h => h ▸ ha) (hw.transitive ha)

theorem rud_subset_universeL {a : ZFSet.{u}} (ha : a ∈ Constructible.universeL) :
    (rud a).toSet ⊆ Constructible.universeL := rud_subset_model Constructible.zfMinus ha

end
end Square.Jensen
