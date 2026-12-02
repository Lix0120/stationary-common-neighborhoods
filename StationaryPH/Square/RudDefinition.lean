import StationaryPH.Square.RudGeneration

namespace Square.Jensen
open Set Forcing Forcing.SetFormula FirstOrder
universe u
noncomputable section

namespace Basis
variable {W : Set ZFSet.{u}} {α : Type}

private theorem bounded_eval (k : Basis) {α : Type} (x a b c : α) :
    Bounded (fun v : α → ZFSet.{u} => v x = k.eval (v a) (v b) (v c)) := by
  let r : Fin 3 → α := ![a,b,c]
  apply (simple_eq (simple_var x) ((k.term.code id).simple.map r)).congr
  intro v
  rw [Term.eval_code]
  have h : (v ∘ r) ∘ id = ![v a,v b,v c] := by funext i; fin_cases i <;> rfl
  rw [h]; rfl

def evalF (k : Basis) (x a b c : α) : Fml α := (bounded_eval.{u} k x a b c).choose.formula id

theorem realize_evalF (hW : Transitive W) (k : Basis) (ρ : α → W) (x a b c : α) :
    (evalF.{u} k x a b c).Realize ρ ↔ (ρ x).1 = k.eval (ρ a).1 (ρ b).1 (ρ c).1 :=
  (Delta.absolute hW _ _ _).trans ((bounded_eval k x a b c).choose_spec _)

private def disj : List (Fml α) → Fml α
  | [] => ⊥
  | φ :: t => φ ⊔ disj t

private theorem realize_disj (ρ : α → W) (t : List (Fml α)) :
    (disj t).Realize ρ ↔ ∃ φ ∈ t, φ.Realize ρ := by
  induction t with
  | nil => simp [disj]
  | cons φ t ih => simp [disj,ih]

private def evalAnyF (x a b c : α) : Fml α :=
  disj (Finset.univ.toList.map (fun k => evalF.{u} k x a b c))

private theorem realize_evalAnyF (hW : Transitive W) (ρ : α → W) (x a b c : α) :
    (evalAnyF.{u} x a b c).Realize ρ ↔ ∃ k : Basis, (ρ x).1 = k.eval (ρ a).1 (ρ b).1 (ρ c).1 := by
  rw [evalAnyF,realize_disj]
  simp only [List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and]
  exact ⟨fun ⟨_,⟨k,rfl⟩,h⟩ => ⟨k,(realize_evalF hW k ρ _ _ _ _).1 h⟩,
    fun ⟨k,h⟩ => ⟨_,⟨k,rfl⟩,(realize_evalF hW k ρ _ _ _ _).2 h⟩⟩

private def childF (d l x : α) : Fml α := exIn l fun e i => hasEdge (e d) i (e x)

private theorem realize_childF (hw : Transitive W) (ρ : α → W) (d l x : α) :
    (childF d l x).Realize ρ ↔ child (ρ d).1 (ρ l).1 (ρ x).1 := by
  simp only [childF,realize_exIn hw,realize_hasEdge hw,extend,Sum.elim_inl,Sum.elim_inr]
  simp only [child,exists_prop]

private def allowedF (a d l x : α) : Fml α := isEq x a ⊔ (isMem x a ⊔
  exSets fun i y => exSets fun j z => exSets fun k t =>
    childF (k (j (i d))) (k (j (i l))) (k (j y)) ⊓
    (childF (k (j (i d))) (k (j (i l))) (k z) ⊓
    (childF (k (j (i d))) (k (j (i l))) t ⊓ evalAnyF.{u} (k (j (i x))) (k (j y)) (k z) t)))

private theorem realize_allowedF (hw : Transitive W) (ρ : α → W) (a d l x : α) :
    (allowedF.{u} a d l x).Realize ρ ↔ allowed (ρ a).1 (ρ d).1 (ρ l).1 (ρ x).1 := by
  simp only [allowedF,Language.Formula.realize_sup,Language.Formula.realize_inf,realize_isEq,
    realize_isMem,realize_exSets,realize_childF hw,realize_evalAnyF hw,extend,Sum.elim_inl,Sum.elim_inr]
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  have mem {y} (h : child (ρ d).1 (ρ l).1 y) : y ∈ W := by
    obtain ⟨_,_,he⟩ := h; exact (coordinates_mem hw (ρ d).2 he).2
  exact ⟨fun ⟨y,z,t,h⟩ => ⟨y.1,z.1,t.1,h⟩, fun ⟨y,z,t,hy,hz,ht,he⟩ =>
    ⟨⟨y,mem hy⟩,⟨z,mem hz⟩,⟨t,mem ht⟩,hy,hz,ht,he⟩⟩

private def validF (a d : α) : Fml α := allSets fun i l => allSets fun j x =>
  (hasEdge (j (i d)) (j l) x).imp (allowedF.{u} (j (i a)) (j (i d)) (j l) x)

private theorem realize_validF (hw : Transitive W) (ρ : α → W) (a d : α) :
    (validF.{u} a d).Realize ρ ↔ valid (ρ a).1 (ρ d).1 := by
  simp only [validF,realize_allSets,Language.Formula.realize_imp,realize_hasEdge hw,realize_allowedF hw,
    extend,Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun h l x he => h ⟨l,(coordinates_mem hw (ρ d).2 he).1⟩ ⟨x,(coordinates_mem hw (ρ d).2 he).2⟩ he,
    fun h l x he => h l.1 x.1 he⟩

end Basis

/-- Uniform membership in rud(A) over any transitive class closed under rudimentary functions. -/
def memRudF {α : Type} (x a : α) : Fml α := exSets fun i d => exSets fun j l =>
  hasEdge (j d) l (j (i x)) ⊓ Basis.validF.{u} (j (i a)) (j d)

theorem realize_memRudF {W : Set ZFSet.{u}} (hw : Transitive W) (closed : Closed W)
    {α : Type} (ρ : α → W) (x a : α) :
    (memRudF.{u} x a).Realize ρ ↔ (ρ x).1 ∈ rud (ρ a).1 := by
  simp only [memRudF,realize_exSets,Language.Formula.realize_inf,realize_hasEdge hw,Basis.realize_validF hw,
    extend,Sum.elim_inl,Sum.elim_inr]
  apply Iff.trans _ (Basis.generated_iff hw closed (ρ a).2)
  exact ⟨fun ⟨d,l,h⟩ => ⟨d.1,d.2,l.1,l.2,h⟩,fun ⟨d,hd,l,hl,h⟩ => ⟨⟨d,hd⟩,⟨l,hl⟩,h⟩⟩

def rudF {α : Type} (y a : α) : Fml α := allSets fun i x => (isMem x (i y)).iff (memRudF.{u} x (i a))

theorem realize_rudF {W : Set ZFSet.{u}} (hw : Transitive W) (closed : Closed W)
    {α : Type} (ρ : α → W) (y a : α) : (rudF.{u} y a).Realize ρ ↔ (ρ y).1 = rud (ρ a).1 := by
  simp only [rudF,realize_allSets,Language.Formula.realize_iff,realize_isMem,realize_memRudF hw closed,
    extend,Sum.elim_inl,Sum.elim_inr]
  have h : (rud (ρ a).1).toSet ⊆ W := closure_least closed fun z hz =>
    (ZFSet.mem_insert_iff.1 hz).elim (fun e => e ▸ (ρ a).2) (hw (ρ a).2)
  exact ⟨ext_on (fun _ h => hw (ρ y).2 h) (fun _ hz => h hz),fun he _ => he ▸ Iff.rfl⟩

/-- The rudimentary closure of a constructible set is constructible. -/
theorem rud_mem_universeL {a : ZFSet.{u}} (ha : a ∈ Constructible.universeL) : rud a ∈ Constructible.universeL := by
  let W := Constructible.universeL.{u}
  have hb := rud_subset_universeL ha
  obtain ⟨β,hβ⟩ := Constructible.stage_for (fun x : (rud a).toSet => (⟨x.1,hb x.2⟩ : W))
  have hs := Constructible.separation.sep_mem Constructible.universeL_transitive
    (memRudF.{u} (Sum.inl ()) (Sum.inr ())) (fun _ => (⟨a,ha⟩ : W)) (Constructible.level_mem_universeL β)
    (fun z => z ∈ rud a) (fun _ _ => realize_memRudF Constructible.universeL_transitive (closed_of_zfMinus Constructible.zfMinus) _ _ _)
  have e : (Constructible.level β).sep (· ∈ rud a) = rud a := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_sep]; exact ⟨And.right,fun h => ⟨hβ ⟨z,h⟩,h⟩⟩
  exact e ▸ hs

end
end Square.Jensen
