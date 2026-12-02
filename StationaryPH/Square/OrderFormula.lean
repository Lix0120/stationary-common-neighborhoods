import StationaryPH.Square.BoundedTerms
import StationaryPH.Square.WellOrderStep

namespace Square.Jensen
open Set Function
universe u
noncomputable section
namespace FiniteClosure
open Term

private theorem bOr {ι : Type} {P Q : (ι → ZFSet.{u}) → Prop} (p : Bounded P) (q : Bounded Q) :
    Bounded (fun v => P v ∨ Q v) := (p.neg.conj q.neg).neg.congr fun _ => by tauto

private theorem bConst {ι : Type} (i : ι) (p : Prop) : Bounded (fun _ : ι → ZFSet.{u} => p) := by
  have ht : Bounded (fun _ : ι → ZFSet.{u} => True) :=
    (simple_eq (simple_var i) (simple_var i)).congr fun _ => by simp
  by_cases h : p
  · exact ht.congr fun _ => iff_of_true trivial h
  · exact ht.neg.congr fun _ => by simp [h]

private theorem finiteEx {ι σ : Type} [Fintype σ] (i : ι) {P : σ → (ι → ZFSet.{u}) → Prop}
    (h : ∀ k, Bounded (P k)) : Bounded (fun v => ∃ k, P k v) := by
  classical
  have aux (s : Finset σ) : Bounded (fun v => ∃ k ∈ s, P k v) := by
    induction s using Finset.induction with
    | empty => exact (bConst i False).congr fun _ => by simp
    | @insert x s _ ih =>
      exact (bOr (h x) ih).congr fun _ => by simp
  exact (aux Finset.univ).congr fun _ => by simp

private def dom {ι : Type} (a : Term ι) := (Term.pair a a.singleton).sUnion

private theorem eval_dom {ι : Type} (a : Term ι) (v : ι → ZFSet.{u}) :
    (dom a).eval v = Insert.insert (a.eval v) (a.eval v) := by
  apply ZFSet.ext; intro z
  simp only [dom,eval_sUnion,Term.eval,ZFSet.mem_sUnion,ZFSet.mem_pair,eval_singleton,ZFSet.mem_singleton,ZFSet.mem_insert_iff]
  constructor
  · rintro ⟨t,h,ht⟩
    rcases h with rfl | rfl
    · exact Or.inr ht
    · exact Or.inl (ZFSet.mem_singleton.1 ht)
  · rintro (rfl | h)
    · exact ⟨_,Or.inr rfl,ZFSet.mem_singleton.2 rfl⟩
    · exact ⟨_,Or.inl rfl,h⟩

private abbrev Triple (ι : Type) := Option (Option (Option ι))
private abbrev up {ι : Type} (i : ι) : Triple ι := some (some (some i))
private def vars {ι : Type} : Fin 3 → Term (Triple ι) := ![.var (some (some none)),.var (some none),.var none]
private def ext3 {ι : Type} (v : ι → ZFSet.{u}) (s : Fin 3 → ZFSet.{u}) := env (env (env v (s 0)) (s 1)) (s 2)

private theorem eval_vars {ι : Type} (v : ι → ZFSet.{u}) (s : Fin 3 → ZFSet.{u}) (i : Fin 3) :
    (vars i : Term (Triple ι)).eval (ext3 v s) = s i := by fin_cases i <;> rfl

private theorem bTriples {ι : Type} [Fintype ι] (a : Term ι)
    {P : (Triple ι → ZFSet.{u}) → Prop} (h : Bounded P) : Bounded (fun v =>
      ∃ s : Fin 3 → ZFSet.{u}, (∀ i, s i ∈ Insert.insert (a.eval v) (a.eval v)) ∧ P (ext3 v s)) := by
  let d := dom a
  have h1 := d.simple.exists_mem (fun i => some (some i)) h
  have h2 := d.simple.exists_mem some h1
  have h3 := d.simple.exists_mem id h2
  refine h3.congr fun v => ?_
  change (∃ x ∈ d.eval v, ∃ y ∈ d.eval v, ∃ z ∈ d.eval v, P (env (env (env v x) y) z)) ↔ _
  simp only [d,eval_dom]
  constructor
  · rintro ⟨x,hx,y,hy,z,hz,hp⟩
    exact ⟨![x,y,z],fun i => by fin_cases i <;> assumption,hp⟩
  · rintro ⟨s,hs,hp⟩
    exact ⟨_,hs 0,_,hs 1,_,hs 2,hp⟩

private def raw {a : ZFSet.{u}} (k : Option Basis) (s : Fin 3 → Base a) : Code a :=
  k.elim (.inl (s 0)) (fun l => .inr (l,s 0,s 1,s 2))

private theorem raw_surj {a : ZFSet.{u}} (p : Code a) : ∃ k s, raw k s = p := by
  rcases p with x | ⟨k,x,y,z⟩
  · exact ⟨none,fun _ => x,rfl⟩
  · exact ⟨some k,![x,y,z],rfl⟩

private def output (k : Option Basis) (s : Fin 3 → ZFSet.{u}) :=
  k.elim (s 0) (fun l => l.eval (s 0) (s 1) (s 2))

private theorem output_raw {a : ZFSet.{u}} (k : Option Basis) (s : Fin 3 → Base a) :
    decode (raw k s) = output k (fun i => (s i).1) := by cases k <;> rfl

private def compareRaw (r a : ZFSet.{u}) (k l : Option Basis) (s t : Fin 3 → ZFSet.{u}) : Prop :=
  match k,l with
  | none,none => baseLess r a (s 0) (t 0)
  | some _,none => False
  | none,some _ => True
  | some k,some l => index k < index l ∨ k = l ∧
    (baseLess r a (s 0) (t 0) ∨ s 0 = t 0 ∧
    (baseLess r a (s 1) (t 1) ∨ s 1 = t 1 ∧ baseLess r a (s 2) (t 2)))

private theorem compare_raw {r a : ZFSet.{u}} (k l : Option Basis) (s t : Fin 3 → Base a) :
    codeLess r a (raw k s) (raw l t) ↔ compareRaw r a k l (fun i => (s i).1) (fun i => (t i).1) := by
  cases k <;> cases l <;> simp only [raw,Option.elim_none,Option.elim_some,codeLess,compareRaw,Subtype.ext_iff]

private theorem less_iff {r a x y : ZFSet.{u}} : less r a x y ↔
    ∃ k s, (∀ i : Fin 3, s i ∈ Insert.insert a a) ∧ output k s = x ∧
      ¬ ∃ l t, (∀ i : Fin 3, t i ∈ Insert.insert a a) ∧ output l t = y ∧ ¬ compareRaw r a k l s t := by
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨k,s,rfl⟩ := raw_surj p
    refine ⟨k,fun i => (s i).1,fun i => (s i).2,(output_raw _ _).symm.trans hp,?_⟩
    rintro ⟨l,t,ht,hy,hn⟩
    let tt (i) : Base a := ⟨t i,ht i⟩
    exact hn ((compare_raw k l s tt).1 (h (raw l tt) ((output_raw _ _).trans hy)))
  · rintro ⟨k,s,hs,hx,h⟩
    let ss (i) : Base a := ⟨s i,hs i⟩
    refine ⟨raw k ss,(output_raw _ _).trans hx,?_⟩
    intro q hq
    obtain ⟨l,t,rfl⟩ := raw_surj q
    apply (compare_raw _ _ _ _).2
    exact by_contra fun hn => h ⟨l,fun i => (t i).1,fun i => (t i).2,(output_raw _ _).symm.trans hq,hn⟩

private def valueTerm {ι : Type} (k : Option Basis) (s : Fin 3 → Term ι) :=
  k.elim (s 0) (fun l => l.term.substitute s)

private theorem valueTerm_eval {ι : Type} (k : Option Basis) (s : Fin 3 → Term ι) (v : ι → ZFSet.{u}) :
    (valueTerm k s).eval v = output k (fun i => (s i).eval v) := by
  cases k with
  | none => rfl
  | some l =>
    apply (eval_substitute _ _ _).trans
    apply congrArg l.term.eval
    funext i; fin_cases i <;> rfl

private theorem bBase {ι : Type} [Fintype ι] (r a x y : Term ι) :
    Bounded (fun v : ι → ZFSet.{u} => baseLess (r.eval v) (a.eval v) (x.eval v) (y.eval v)) :=
  (simple_mem x.simple a.simple).conj (bOr (simple_eq y.simple a.simple)
    ((simple_mem y.simple a.simple).conj ((simple_mem (x.orderedPair y).simple r.simple).congr fun v => by
      rw [eval_orderedPair])))

private theorem bCompare {ι : Type} [Fintype ι] (i : ι) (r a : Term ι) (k l : Option Basis)
    (s t : Fin 3 → Term ι) : Bounded (fun v : ι → ZFSet.{u} =>
      compareRaw (r.eval v) (a.eval v) k l (fun j => (s j).eval v) (fun j => (t j).eval v)) := by
  cases k with
  | none =>
    cases l with
    | none => exact bBase _ _ _ _
    | some l => exact bConst i True
  | some k =>
    cases l with
    | none => exact bConst i False
    | some l =>
      exact bOr (bConst i (index k < index l)) ((bConst i (k = l)).conj
        (bOr (bBase _ _ _ _) ((simple_eq (s 0).simple (t 0).simple).conj
          (bOr (bBase _ _ _ _) ((simple_eq (s 1).simple (t 1).simple).conj (bBase _ _ _ _))))))

private theorem bLess {ι : Type} [Fintype ι] (i : ι) (r a x y : Term ι) :
    Bounded (fun v : ι → ZFSet.{u} => less (r.eval v) (a.eval v) (x.eval v) (y.eval v)) := by
  let upTerm {σ : Type} (f : Term σ) := f.map up
  let valEq {σ : Type} [Fintype σ] (k : Option Basis) (t : Term σ) :=
    simple_eq (valueTerm k vars).simple (upTerm t).simple
  have H (k l : Option Basis) := bCompare (up (up i)) (upTerm (upTerm r)) (upTerm (upTerm a))
    k l (fun j => upTerm (vars j)) vars
  have negExists (k : Option Basis) := (finiteEx (up i) (fun l =>
    bTriples (upTerm a) ((valEq l (upTerm y)).conj (H k l).neg))).neg
  refine (finiteEx i (fun k => bTriples a ((valEq k x).conj (negExists k)))).congr fun v => ?_
  simp only [valueTerm_eval,upTerm,eval_map,eval_vars,ext3,env,Function.comp_def,up,Option.elim_some]
  exact less_iff.symm

private def cart {ι : Type} (d : Term ι) : Term ι :=
  .union d (d.lift.image (orderedPair bound.lift bound))

private theorem eval_cart {ι : Type} (d : Term ι) (v : ι → ZFSet.{u}) :
    (cart d).eval v = ZFSet.prod (d.eval v) (d.eval v) := by
  apply ZFSet.ext; intro z
  simp only [cart,mem_eval_union,eval_image,ZFSet.mem_range,eval_orderedPair,eval_lift,ZFSet.mem_prod]
  constructor
  · rintro ⟨x,hx,y,he⟩
    exact ⟨x,hx,y.1,by simpa only [ZFSet.mem_toSet,eval_lift] using y.2,he.symm⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨x,hx,⟨y,by simpa only [ZFSet.mem_toSet,eval_lift] using hy⟩,rfl⟩

private def pairTest : Delta (Option (Fin 2)) :=
  (bLess.{u} none (Term.var (some 0)) (Term.var (some 1)) (coord false bound) (coord true bound)).choose

private theorem pairTest_spec (r a x y : ZFSet.{u}) :
    pairTest.{u}.eval (env ![r,a] (ZFSet.pair x y)) ↔ less r a x y := by
  have h := (bLess none (Term.var (some (0 : Fin 2))) (Term.var (some 1)) (coord false bound)
    (coord true bound)).choose_spec (env ![r,a] (ZFSet.pair x y))
  dsimp only at h
  rw [eval_coord_pair false _ _ x y rfl,eval_coord_pair true _ _ x y rfl] at h
  exact h

/-- Jensen, Corollary 1.11. The rudimentary operation extending a well-order of a to S(a). -/
def orderTerm : Term (Fin 2) :=
  let d := stepTerm.substitute (fun _ => Term.var 1)
  (cart d).separate pairTest.{u}

def extendOrder (r a : ZFSet.{u}) := orderTerm.{u}.eval ![r,a]

theorem mem_extendOrder {r a z : ZFSet.{u}} : z ∈ extendOrder r a ↔
    ∃ x ∈ step a, ∃ y ∈ step a, z = ZFSet.pair x y ∧ less r a x y := by
  unfold extendOrder orderTerm
  rw [mem_separate,eval_cart,ZFSet.mem_prod]
  have e : (stepTerm.substitute fun _ => (Term.var (1 : Fin 2))).eval ![r,a] = step a := by
    rw [eval_substitute]; apply congrArg stepTerm.eval
    funext i; fin_cases i; rfl
  rw [e]
  constructor
  · rintro ⟨⟨x,hx,y,hy,rfl⟩,h⟩
    exact ⟨x,hx,y,hy,rfl,(pairTest_spec _ _ _ _).1 h⟩
  · rintro ⟨x,hx,y,hy,rfl,h⟩
    exact ⟨⟨x,hx,y,hy,rfl⟩,(pairTest_spec _ _ _ _).2 h⟩

theorem pair_mem_extendOrder {r a x y : ZFSet.{u}} (hx : x ∈ step a) (hy : y ∈ step a) :
    ZFSet.pair x y ∈ extendOrder r a ↔ less r a x y := by
  rw [mem_extendOrder]
  constructor
  · rintro ⟨s,_,t,_,e,h⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.1 e
    exact h
  · exact fun h => ⟨x,hx,y,hy,rfl,h⟩

theorem extendOrder_wellOrder (r a : ZFSet.{u}) [IsWellOrder a.toSet (rel r a)] :
    IsWellOrder (step a).toSet (rel (extendOrder r a) (step a)) := by
  have e : rel (extendOrder r a) (step a) = fun (x y : (step a).toSet) => less r a x.1 y.1 := by
    funext x y; exact propext (pair_mem_extendOrder x.2 y.2)
  rw [e]
  exact wellOrder_less r a

theorem extendOrder_old {r a x y : ZFSet.{u}} (hx : x ∈ a) (hy : y ∈ a) :
    ZFSet.pair x y ∈ extendOrder r a ↔ ZFSet.pair x y ∈ r := by
  rw [pair_mem_extendOrder (subset_step a hx) (subset_step a hy)]
  let s : Base a := ⟨x,ZFSet.mem_insert_iff.2 (Or.inr hx)⟩
  let t : Base a := ⟨y,ZFSet.mem_insert_iff.2 (Or.inr hy)⟩
  rw [show less r a x y ↔ baseLess r a x y from less_base s t]
  have h : y ≠ a := fun e => ZFSet.mem_irrefl a (by rwa [e] at hy)
  simp [baseLess,hx,hy,h]

theorem extendOrder_end {r a x y : ZFSet.{u}} (hx : x ∈ a) (hy : y ∈ step a) (hn : y ∉ a) :
    ZFSet.pair x y ∈ extendOrder r a := by
  apply (pair_mem_extendOrder (subset_step a hx) hy).2
  let s : Base a := ⟨x,ZFSet.mem_insert_iff.2 (Or.inr hx)⟩
  by_cases h : y ∈ Insert.insert a a
  · apply (less_base s ⟨y,h⟩).2
    exact ⟨hx,Or.inl ((ZFSet.mem_insert_iff.1 h).resolve_right hn)⟩
  · exact less_new s h

end FiniteClosure
end
end Square.Jensen
