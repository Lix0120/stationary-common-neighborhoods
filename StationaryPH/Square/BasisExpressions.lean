import StationaryPH.Square.JensenCodes
import StationaryPH.Square.BoundedTerms

namespace Square.Jensen
open Set Extraction.InternalSets
universe u v
noncomputable section

open private Basis.tab Basis.eval_diff Basis.eval_pair Basis.domainSet Basis.eval_domain Basis.eval_second
  Basis.eval_pull Basis.left Basis.left_pair Basis.eval_union Basis.eval_const Basis.mem_domain from StationaryPH.Square.RudBasis

namespace Expression
/-- A finite basis expression for evaluating a rudimentary function on tables with a common domain. -/
def tables {σ : Type v} : {n : ℕ} → Rud n → Expression σ → (Fin n → Expression σ) → Expression σ
  | _, .proj i, _, w => w i
  | _, .diff i j, d, w => .node .diffGraph d (w i) (w j)
  | _, .pair i j, d, w => .node .pairGraph d (w i) (w j)
  | _, .comp f g, d, w => tables f d (fun i => tables (g i) d w)
  | _, .union f, d, w =>
    let s := .node .domain d (w 0) d
    let b := tables f s (Fin.cons (.node .second s d d) (fun i => .node .pull s (w i.succ) d))
    .node .unionGraph d (w 0) b

theorem eval_tables {σ : Type v} {n : ℕ} (f : Rud n) (v : σ → ZFSet.{u}) (d : Expression σ)
    (w : Fin n → Expression σ) {D : ZFSet.{u}} (p : Fin n → D.toSet → ZFSet.{u}) (hd : d.eval v = D)
    (hw : ∀ i, (w i).eval v = Basis.tab D (p i)) :
    (tables f d w).eval v = Basis.tab D (fun z => f.eval (fun i => p i z)) := by
  induction f generalizing d D with
  | proj i => exact hw i
  | diff i j => simpa only [tables,eval,hd,hw] using Basis.eval_diff D (p i) (p j)
  | pair i j => simpa only [tables,eval,hd,hw] using Basis.eval_pair D (p i) (p j)
  | comp g h ihg ih => exact ihg d _ (fun i z => (h i).eval (fun j => p j z)) hd (fun i => ih i d w p hd hw)
  | @union n g ih =>
    let s : Expression σ := .node .domain d (w 0) d
    let t := Basis.domainSet D (p 0)
    let h (j : Fin (n+1)) (z : t.toSet) : ZFSet.{u} := Fin.cases (secondCoord z.1) (fun i => p i.succ (Basis.left z)) j
    let b : Fin (n+1) → Expression σ := Fin.cons (.node .second s d d) (fun i => .node .pull s (w i.succ) d)
    have hs : s.eval v = t := by simpa only [s,t,eval,hd,hw] using Basis.eval_domain D (p 0) D
    have hb : ∀ i, (b i).eval v = Basis.tab t (h i) := by
      refine Fin.cases ?_ (fun i => ?_)
      · simpa only [b,Fin.cons_zero,eval,hs,hd] using Basis.eval_second D (p 0)
      · simpa only [b,Fin.cons_succ,eval,hs,hd,hw] using Basis.eval_pull D (p 0) (p i.succ)
    have HH := ih s b h hs hb
    change Basis.unionGraph.eval (d.eval v) ((w 0).eval v) ((tables g s b).eval v) = _
    rw [hd,hw,HH,Basis.eval_union]
    apply congrArg (Extraction.InternalSets.graph (fun i : D.toSet => i.1))
    funext z
    apply congrArg ZFSet.sUnion
    apply congrArg ZFSet.range
    funext y
    apply congrArg (Rud.eval g)
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact secondCoord_pair z.1 y.1
    · exact congrArg (p i.succ) (Basis.left_pair z y)

/-- A rudimentary definition compiles to a single expression in the finite basis. -/
def ofRud {n : ℕ} (f : Rud n) (i : Fin n) : Expression (Fin n) :=
  let d := .node .singleton (.leaf i) (.leaf i) (.leaf i)
  .node .app (tables f d (fun j => .node .constGraph d (.leaf j) (.leaf i))) (.leaf i) (.leaf i)

theorem eval_ofRud {n : ℕ} (f : Rud n) (i : Fin n) (v : Fin n → ZFSet.{u}) :
    (ofRud f i).eval v = f.eval v := by
  let a := v i
  let d : Expression (Fin n) := .node .singleton (.leaf i) (.leaf i) (.leaf i)
  let D : ZFSet.{u} := {a}
  let s : D.toSet := ⟨a,ZFSet.mem_singleton.2 rfl⟩
  have hd : d.eval v = D := by simp [d,D,a,eval,Basis.eval,Basis.term,Term.eval]
  let w (j : Fin n) : Expression (Fin n) := .node .constGraph d (.leaf j) (.leaf i)
  have hw (j : Fin n) : (w j).eval v = Basis.tab D (fun _ => v j) := by
    simpa only [w,eval,hd] using Basis.eval_const D (v j) (v i)
  change Basis.app.eval ((tables f d w).eval v) a a = _
  rw [eval_tables f v d w (fun i _ => v i) hd hw]
  simp only [Basis.eval,Basis.term,Term.eval_app]
  exact valueAt_graph Subtype.val_injective (f := fun _ : D.toSet => f.eval v) s

def ofTerm {n : ℕ} (t : Term (Fin n)) (i : Fin n) := ofRud (t.code id) i

theorem eval_ofTerm {n : ℕ} (t : Term (Fin n)) (i : Fin n) (v : Fin n → ZFSet.{u}) :
    (ofTerm t i).eval v = t.eval v := (eval_ofRud _ _ _).trans (t.eval_code id v)

end Expression
end
end Square.Jensen
