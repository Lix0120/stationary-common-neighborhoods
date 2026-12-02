import StationaryPH.Square.BasisExpressions
import StationaryPH.Square.OrderFormula
import StationaryPH.Square.RudimentaryHistory

namespace Square.Jensen
open Set Function Extraction.InternalSets
open Auxiliary (part part_pair)
open RudHistory (field eval_field)
universe u v
noncomputable section
namespace Expression

def opTag (k : Basis) : ZFSet.{u} := natCode (FiniteClosure.index k + 1)

theorem opTag_inj : Injective opTag.{u} := by
  intro k l h
  have e := Nat.add_right_cancel (Coding.natCode_injective h)
  exact (Fintype.equivFin Basis).injective (Fin.ext e)

theorem opTag_ne_empty (k : Basis) : opTag.{u} k ≠ ∅ := fun h => by
  have e := Coding.natCode_injective (show natCode.{u} (FiniteClosure.index k + 1) = natCode 0 from h)
  omega

def nodeCode (k : Basis) (a b c : ZFSet.{u}) := ZFSet.pair (opTag k) (ZFSet.pair a (ZFSet.pair b c))

def material {ι : Type v} (v : ι → ZFSet.{u}) : Expression ι → ZFSet.{u}
  | .leaf i => ZFSet.pair ∅ (v i)
  | .node k a b c => nodeCode k (material v a) (material v b) (material v c)

def natTerm {ι : Type} (d : Term ι) : ℕ → Term ι
  | 0 => d.empty
  | n+1 => let p := natTerm d n; (Term.pair p p.singleton).sUnion

theorem eval_natTerm {ι : Type} (d : Term ι) (v : ι → ZFSet.{u}) (n : ℕ) :
    (natTerm d n).eval v = natCode n := by
  induction n with
  | zero => exact Term.eval_empty _ _
  | succ n ih =>
    apply ZFSet.ext; intro z
    simp only [natTerm,Term.eval_sUnion,Term.eval,ZFSet.mem_sUnion,ZFSet.mem_pair,Term.eval_singleton,ih,
      Coding.natCode_succ,ZFSet.mem_insert_iff,ZFSet.mem_singleton]
    constructor
    · rintro ⟨a,(rfl | rfl),h⟩
      · exact Or.inr h
      · exact Or.inl (ZFSet.mem_singleton.1 h)
    · rintro (rfl | h)
      · exact ⟨_,Or.inr rfl,ZFSet.mem_singleton.2 rfl⟩
      · exact ⟨_,Or.inl rfl,h⟩

theorem natCode_mem_closed {W : Set ZFSet.{u}} (c : Closed W) (nW : W.Nonempty) (n : ℕ) : natCode n ∈ W := by
  obtain ⟨x,hx⟩ := nW
  rw [← eval_natTerm (Term.var (0 : Fin 1)) ![x] n]
  exact Closed.term c _ _ (by intro i; fin_cases i; exact hx)

theorem material_mem {ι : Type v} {W : Set ZFSet.{u}} (c : Closed W) (nw : W.Nonempty) (v : ι → ZFSet.{u}) (h : ∀ i, v i ∈ W) (t : Expression ι) :
    t.material v ∈ W := by
  induction t with
  | leaf i => exact Closed.pairCode c (natCode_mem_closed c nw 0) (h i)
  | node k a b t ha hb ht =>
    exact Closed.pairCode c (natCode_mem_closed c nw _) (Closed.pairCode c ha (Closed.pairCode c hb ht))

/-- A row gives an expression code and its value. -/
def row (d h p : ZFSet.{u}) : Prop :=
  let s := part false p
  let x := part true p
  (part false s = ∅ ∧ x = valueAt d (part true s)) ∨ ∃ k : Basis, ∃ a ∈ h, ∃ b ∈ h, ∃ c ∈ h,
    s = nodeCode k (part false a) (part false b) (part false c) ∧ x = k.eval (part true a) (part true b) (part true c)

def valid (d h : ZFSet.{u}) := ∀ p ∈ h, row d h p

private theorem row_mono {d h g p : ZFSet.{u}} (le : h ⊆ g) (hp : row d h p) : row d g p := by
  rcases hp with hh | ⟨k,a,ha,b,hb,c,hc,e,v⟩
  · exact Or.inl hh
  · exact Or.inr ⟨k,a,le ha,b,le hb,c,le hc,e,v⟩

private theorem cert_sound {ι : Type v} (v w : ι → ZFSet.{u}) (d : ZFSet.{u}) (hw : ∀ i, valueAt d (v i) = w i)
    {h : ZFSet.{u}} (hv : valid d h) (t : Expression ι) {p : ZFSet.{u}} (hp : p ∈ h) (he : part false p = t.material v) :
    part true p = t.eval w := by
  induction t generalizing p with
  | leaf i =>
    rcases hv p hp with ⟨_,e⟩ | ⟨k,a,_,b,_,c,_,e,_⟩
    · simpa only [he,material,part_pair,if_true,hw] using e
    · exact False.elim (opTag_ne_empty k ((ZFSet.pair_inj.1 (he.symm.trans e)).1.symm))
  | node k a b c ha hb hc =>
    rcases hv p hp with ⟨e,_⟩ | ⟨l,x,hx,y,hy,z,hz,e,ev⟩
    · rw [he] at e
      exact False.elim (opTag_ne_empty k (by simpa only [material,nodeCode,part_pair,Bool.false_eq_true,if_false] using e))
    · have ee := ZFSet.pair_inj.1 (he.symm.trans e)
      obtain rfl := opTag_inj ee.1
      have e₁ := ZFSet.pair_inj.1 ee.2
      have e₂ := ZFSet.pair_inj.1 e₁.2
      rw [ev,ha hx e₁.1.symm,hb hy e₂.1.symm,hc hz e₂.2.symm]; rfl

private def certificate {ι : Type v} (v w : ι → ZFSet.{u}) (t : Expression ι) : ZFSet.{u} :=
  let p := ZFSet.pair (t.material v) (t.eval w)
  match t with
  | .leaf _ => {p}
  | .node _ a b c => Insert.insert p ((certificate v w a ∪ certificate v w b) ∪ certificate v w c)

private theorem root_mem {ι : Type v} (v w : ι → ZFSet.{u}) (t : Expression ι) :
    ZFSet.pair (t.material v) (t.eval w) ∈ certificate v w t := by
  cases t with
  | leaf i => exact ZFSet.mem_singleton.2 rfl
  | node k a b c => exact ZFSet.mem_insert _ _

private theorem valid_certificate {ι : Type v} (v w : ι → ZFSet.{u}) (d : ZFSet.{u})
    (hw : ∀ i, valueAt d (v i) = w i) (t : Expression ι) : valid d (certificate v w t) := by
  induction t with
  | leaf i =>
    intro p hp
    obtain rfl := ZFSet.mem_singleton.1 hp
    left
    simp only [part_pair,material,Bool.false_eq_true,if_false,if_true,eval,hw]
    trivial
  | node k a b c ha hb hc =>
    let t := node k a b c
    let H := certificate v w t
    let root (s : Expression ι) := ZFSet.pair (s.material v) (s.eval w)
    have mem (p : ZFSet.{u}) : p ∈ H ↔ p = root t ∨ (p ∈ certificate v w a ∨ p ∈ certificate v w b) ∨ p ∈ certificate v w c := by
      simp only [H,t,certificate,ZFSet.mem_insert_iff,ZFSet.mem_union,root]
    have leA : certificate v w a ⊆ H := fun {p} h => (mem p).2 (Or.inr (Or.inl (Or.inl h)))
    have leB : certificate v w b ⊆ H := fun {p} h => (mem p).2 (Or.inr (Or.inl (Or.inr h)))
    have leC : certificate v w c ⊆ H := fun {p} h => (mem p).2 (Or.inr (Or.inr h))
    intro p hp
    rcases (mem p).1 hp with rfl | (hp | hp) | hp
    · right
      refine ⟨k,root a,leA (root_mem _ _ _),root b,leB (root_mem _ _ _),root c,leC (root_mem _ _ _),?_⟩
      simp only [root,part_pair,Bool.false_eq_true,if_false,if_true,t,material,eval,true_and]
    · exact row_mono leA (ha _ hp)
    · exact row_mono leB (hb _ hp)
    · exact row_mono leC (hc _ hp)

private theorem certificate_mem {ι : Type v} {W : Set ZFSet.{u}} (c : Closed W) (nw : W.Nonempty) (v w : ι → ZFSet.{u})
    (hv : ∀ i, v i ∈ W) (hw : ∀ i, w i ∈ W) (t : Expression ι) : certificate v w t ∈ W := by
  have val (s : Expression ι) : s.eval w ∈ W := by
    induction s with
    | leaf i => exact hw i
    | node k a b t ha hb ht => exact Basis.of_closed c k ha hb ht
  have h (s) := Closed.pairCode c (material_mem c nw v hv s) (val s)
  induction t with
  | leaf i =>
    simpa [certificate,Rud.eval] using (c (Rud.pair (0 : Fin 1) 0) (fun _ => ZFSet.pair ((leaf i).material v) ((leaf i).eval w)) (fun _ => h (.leaf i)))
  | node k a b t ha hb ht => exact Closed.insert c (h _) (Closed.binaryUnion c (Closed.binaryUnion c ha hb) ht)

/-- The certificate test for a finite expression is independent of its syntax. -/
theorem eval_iff_certificate {ι : Type v} {W : Set ZFSet.{u}} (c : Closed W) (nw : W.Nonempty) (v w : ι → ZFSet.{u})
    (hv : ∀ i, v i ∈ W) (hw : ∀ i, w i ∈ W) (d : ZFSet.{u}) (hd : ∀ i, valueAt d (v i) = w i) (t : Expression ι) (x : ZFSet.{u}) :
    (∃ h ∈ W, valid d h ∧ ZFSet.pair (t.material v) x ∈ h) ↔ t.eval w = x := by
  refine ⟨?_,?_⟩
  · rintro ⟨h,_,ok,mem⟩
    exact (cert_sound v w d hd ok t mem (part_pair false _ _)).symm.trans (part_pair true _ _)
  · rintro rfl
    exact ⟨_,certificate_mem c nw v w hv hw t,valid_certificate v w d hd t,root_mem v w t⟩

end Expression
end
end Square.Jensen
