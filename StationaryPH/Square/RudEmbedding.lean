import StationaryPH.Square.RudDefinition

namespace Square.Jensen
open Set Forcing Forcing.SetFormula FirstOrder
universe u
noncomputable section

/-- A rudimentary presentation over a and finitely many parameters in a. -/
structure Presentation (a : ZFSet.{u}) where
  n : ℕ
  param : Fin n → a.toSet
  fn : Rud (n+1)

namespace Presentation

def value {a : ZFSet.{u}} (p : Presentation a) : ZFSet.{u} := p.fn.eval (Fin.cons a (fun i => (p.param i).1))

def map {a b : ZFSet.{u}} (j : a.toSet → b.toSet) (p : Presentation a) : Presentation b :=
  ⟨p.n,j ∘ p.param,p.fn⟩

theorem value_mem {a : ZFSet.{u}} (p : Presentation a) : p.value ∈ rud a := by
  apply closure_closed (Insert.insert a a) p.fn (Fin.cons a (fun i => (p.param i).1))
  exact (Fin.forall_fin_succ.2 ⟨subset_closure _ (ZFSet.mem_insert_iff.2 (Or.inl rfl)),
    fun i => subset_closure _ (ZFSet.mem_insert_iff.2 (Or.inr (p.param i).2))⟩)

theorem exists_of_mem {a x : ZFSet.{u}} (hx : x ∈ rud a) : ∃ p : Presentation a, p.value = x := by
  let S : Set ZFSet.{u} := {z | ∃ p : Presentation a, p.value = z}
  apply closure_least (A := S) (a := Insert.insert a a) _ _ hx
  · intro n g v hv
    choose p hp using hv
    let e := Fintype.equivFin (Σ i, Fin (p i).n)
    let r (i : Fin n) : Fin ((p i).n+1) → Fin (Fintype.card (Σ i, Fin (p i).n)+1) :=
      Fin.cons 0 (fun j => (e ⟨i,j⟩).succ)
    let par (k) := (p (e.symm k).1).param (e.symm k).2
    let fn (i : Fin n) := Rud.comp (p i).fn (fun t => Rud.proj (r i t))
    refine ⟨⟨_,par,Rud.comp g fn⟩,?_⟩
    apply congrArg (Rud.eval g)
    funext i; rw [← hp i]
    apply congrArg (Rud.eval (p i).fn)
    funext t; refine Fin.cases ?_ (fun k => ?_) t
    · rfl
    · change ((p (e.symm (e ⟨i,k⟩)).1).param (e.symm (e ⟨i,k⟩)).2).1 = _
      rw [e.symm_apply_apply]; rfl
  · intro z hz
    rcases ZFSet.mem_insert_iff.1 hz with rfl | hin
    · exact ⟨⟨0,Fin.elim0,.proj 0⟩,rfl⟩
    · exact ⟨⟨1,fun _ => ⟨z,hin⟩,.proj 1⟩,rfl⟩

def choose {a : ZFSet.{u}} (x : (rud a).toSet) : Presentation a := (exists_of_mem x.2).choose

@[simp] theorem value_choose {a : ZFSet.{u}} (x : (rud a).toSet) : (choose x).value = x.1 :=
  (exists_of_mem x.2).choose_spec

/-- The same rudimentary presentations satisfy the same bounded formulas in
elementarily embedded transitive sets. -/
theorem transfer {a b : ZFSet.{u}} (ha : a.IsTransitive) (hb : b.IsTransitive)
    (j : a.toSet ↪ₑ[setLanguage] b.toSet) {ι : Type} (φ : Delta ι) (p : ι → Presentation a) :
    φ.eval (fun i => ((p i).map j).value) ↔ φ.eval (fun i => (p i).value) := by
  let T := Σ i, Fin (p i).n
  let par (t : T) := (p t.1).param t.2
  let r (i : ι) : Fin ((p i).n+1) → Option T := Fin.cons none (fun k => some ⟨i,k⟩)
  let op (i : ι) (w : Option T → ZFSet.{u}) := (p i).fn.eval (w ∘ r i)
  obtain ⟨ψ,hψ⟩ := bounded_subst φ op (fun i => (p i).fn.simple.map (r i))
  have H := j.map_formula (ψ.toFml id) par
  rw [ψ.realize_toFml ha id par,ψ.realize_toFml hb id (j ∘ par),hψ,hψ] at H
  have eqA (i) : op i (fun t => t.elim a (fun k => (par k).1)) = (p i).value := by
    apply congrArg (p i).fn.eval; funext t; induction t using Fin.cases <;> rfl
  have eqB (i) : op i (fun t => t.elim b (fun k => (j (par k)).1)) = ((p i).map j).value := by
    apply congrArg (p i).fn.eval; funext t; induction t using Fin.cases <;> rfl
  simpa only [Function.comp_apply,id_eq,eqA,eqB] using H

end Presentation

namespace Delta

def equal {ι : Type} (i j : ι) : Delta ι := .conj (.all i (.mem none (some j))) (.all j (.mem none (some i)))

theorem eval_equal {ι : Type} (i j : ι) (v : ι → ZFSet.{u}) : (equal i j).eval v ↔ v i = v j := by
  change ((∀ t ∈ v i, t ∈ v j) ∧ (∀ t ∈ v j, t ∈ v i)) ↔ _
  exact ⟨fun ⟨h,k⟩ => ZFSet.ext (fun t => ⟨h t,k t⟩),fun h => ⟨fun _ ht => h ▸ ht,fun _ ht => h.symm ▸ ht⟩⟩

end Delta

namespace RudEmbedding
variable {a b : ZFSet.{u}} (ha : a.IsTransitive) (hb : b.IsTransitive)
variable (j : a.toSet ↪ₑ[setLanguage] b.toSet)

def map (x : (rud a).toSet) : (rud b).toSet :=
  ⟨((Presentation.choose x).map j).value,Presentation.value_mem _⟩

include ha hb

theorem map_value (p : Presentation a) (x : (rud a).toSet) (hp : p.value = x.1) :
    (map j x).1 = (p.map j).value := by
  let q : Fin 2 → Presentation a := ![Presentation.choose x,p]
  have h := Presentation.transfer ha hb j (Delta.equal (0 : Fin 2) 1) q
  rw [Delta.eval_equal,Delta.eval_equal] at h
  exact h.2 ((Presentation.value_choose x).trans hp.symm)

theorem bounded {ι : Type} (φ : Delta ι) (v : ι → (rud a).toSet) :
    φ.eval (fun i => (map j (v i)).1) ↔ φ.eval (fun i => (v i).1) := by
  simpa only [Presentation.value_choose] using
    Presentation.transfer ha hb j φ (fun i => Presentation.choose (v i))

def embedding : (rud a).toSet ↪[setLanguage] (rud b).toSet where
  toFun := map j
  inj' := fun x y h => by
    apply Subtype.ext
    have e := bounded ha hb j (Delta.equal (0 : Fin 2) 1) ![x,y]
    rw [Delta.eval_equal,Delta.eval_equal] at e
    exact e.1 (congrArg Subtype.val h)
  map_fun' := fun {_} f => nomatch f
  map_rel' := fun {_} R => by
    cases R
    intro x
    exact bounded ha hb j (.mem (0 : Fin 2) 1) x

theorem map_self : (map j ⟨a,subset_closure _ (ZFSet.mem_insert_iff.2 (Or.inl rfl))⟩).1 = b :=
  map_value ha hb j ⟨0,Fin.elim0,.proj 0⟩ _ rfl

theorem map_old (x : a.toSet) :
    (map j ⟨x.1,subset_closure _ (ZFSet.mem_insert_iff.2 (Or.inr x.2))⟩).1 = (j x).1 :=
  map_value ha hb j ⟨1,fun _ => x,.proj 1⟩ _ rfl

/-- The rudimentary extension of an elementary embedding is Σ₁-elementary. -/
theorem exists_bounded {ι : Type} (φ : Delta (Option ι)) (v : ι → (rud a).toSet) :
    (∃ y : (rud b).toSet, φ.eval (env (fun i => (map j (v i)).1) y.1)) ↔
    ∃ x : (rud a).toSet, φ.eval (env (fun i => (v i).1) x.1) := by
  constructor
  · rintro ⟨y,hy⟩
    let p (i : ι) := Presentation.choose (v i)
    let q := Presentation.choose y
    let T := Σ i, Fin (p i).n
    let A (t : T) := (p t.1).param t.2
    let U := T ⊕ Fin q.n
    let rn : Fin (q.n+1) → Option U := Fin.cons none (fun k => some (Sum.inr k))
    let rp (i : ι) : Fin ((p i).n+1) → Option U := Fin.cons none (fun k => some (Sum.inl ⟨i,k⟩))
    let op : Option ι → (Option U → ZFSet.{u}) → ZFSet.{u} := fun t =>
      t.elim (fun w => q.fn.eval (w ∘ rn)) (fun i w => (p i).fn.eval (w ∘ rp i))
    have hs (t) : Simple (op t) := by
      cases t with
      | none => exact q.fn.simple.map rn
      | some i => exact (p i).fn.simple.map (rp i)
    obtain ⟨ψ,hψ⟩ := bounded_subst φ op hs
    let Φ : Fml U := ψ.toFml id
    let out {c : ZFSet.{u}} (base : T → c.toSet) (extra : Fin q.n → c.toSet) : Option ι → ZFSet.{u} :=
      env (fun i => (⟨(p i).n,fun k => base ⟨i,k⟩,(p i).fn⟩ : Presentation c).value)
        ((⟨q.n,extra,q.fn⟩ : Presentation c).value)
    have sem {c : ZFSet.{u}} (hc : c.IsTransitive) (base : T → c.toSet) (extra : Fin q.n → c.toSet) :
        Φ.Realize (Sum.elim base extra) ↔ φ.eval (out base extra) := by
      apply (ψ.realize_toFml hc id _).trans
      apply (hψ _).trans
      apply iff_of_eq; apply congrArg φ.eval; funext t
      cases t with
      | none =>
        apply congrArg q.fn.eval; funext k; induction k using Fin.cases <;> rfl
      | some i =>
        apply congrArg (p i).fn.eval; funext k; induction k using Fin.cases <;> rfl
    have eqB : out (j ∘ A) q.param = env (fun i => (map j (v i)).1) y.1 := by
      funext t; cases t with
      | none => exact Presentation.value_choose y
      | some i => rfl
    have H := (j.map_formula (Φ.iExs (Fin q.n)) A).1
      (Language.Formula.realize_iExs.2 ⟨q.param,(sem hb (j ∘ A) q.param).2 (eqB.symm ▸ hy)⟩)
    obtain ⟨t,ht⟩ := Language.Formula.realize_iExs.1 H
    let x : Presentation a := ⟨q.n,t,q.fn⟩
    refine ⟨⟨x.value,x.value_mem⟩,?_⟩
    have he : out A t = env (fun i => (v i).1) x.value := by
      funext k; cases k with
      | none => rfl
      | some i => exact Presentation.value_choose (v i)
    exact he ▸ (sem ha A t).1 ht
  · rintro ⟨x,hx⟩
    let w : Option ι → (rud a).toSet := fun t => t.elim x v
    have h := (bounded ha hb j φ w).2 (by
      have e : (fun t => (w t).1) = env (fun i => (v i).1) x.1 := by funext t; cases t <;> rfl
      exact e.symm ▸ hx)
    have e : (fun t => (map j (w t)).1) = env (fun i => (map j (v i)).1) (map j x).1 := by funext t; cases t <;> rfl
    exact ⟨map j x,e ▸ h⟩

end RudEmbedding
end
end Square.Jensen
