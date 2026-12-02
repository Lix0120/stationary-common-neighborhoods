import StationaryPH.Square.RudBasis
import StationaryPH.Square.RudModel

namespace Square.Jensen
open Set Forcing Forcing.SetFormula
universe u
noncomputable section

namespace Closed

theorem term {W : Set ZFSet.{u}} (hw : Closed W) {n} (t : Term (Fin n)) (v : Fin n → ZFSet.{u})
    (hv : ∀ i, v i ∈ W) : t.eval v ∈ W := by
  have h := hw (t.code id) v hv
  rwa [Term.eval_code] at h

private theorem pair {W : Set ZFSet.{u}} (hw : Closed W) {a b : ZFSet.{u}} (ha : a ∈ W) (hb : b ∈ W) :
    ({a,b} : ZFSet) ∈ W :=
  hw (.pair (0 : Fin 2) 1) ![a,b] (by intro i; fin_cases i <;> assumption)

theorem pairCode {W : Set ZFSet.{u}} (hw : Closed W) {a b : ZFSet.{u}} (ha : a ∈ W) (hb : b ∈ W) :
    ZFSet.pair a b ∈ W :=
  hw.pair (by simpa using hw.pair ha ha) (hw.pair ha hb)

theorem binaryUnion {W : Set ZFSet.{u}} (hw : Closed W) {a b : ZFSet.{u}} (ha : a ∈ W) (hb : b ∈ W) :
    a ∪ b ∈ W := by
  have h := hw.term ((Term.var (0 : Fin 1)).sUnion) ![({a,b} : ZFSet)] (by intro i; fin_cases i; exact hw.pair ha hb)
  rwa [Term.eval_sUnion] at h

theorem insert {W : Set ZFSet.{u}} (hw : Closed W) {a b : ZFSet.{u}} (ha : a ∈ W) (hb : b ∈ W) :
    Insert.insert a b ∈ W := by
  have h := hw.binaryUnion (by simpa using hw.pair ha ha : ({a} : ZFSet) ∈ W) hb
  have e : ({a} : ZFSet) ∪ b = Insert.insert a b := by ext z; simp
  exact e ▸ h

end Closed

namespace Basis

def child (d l x : ZFSet.{u}) := ∃ i ∈ l, ZFSet.pair i x ∈ d

def allowed (a d l x : ZFSet.{u}) := x = a ∨ x ∈ a ∨
  ∃ y z t, child d l y ∧ child d l z ∧ child d l t ∧ ∃ k : Basis, x = k.eval y z t

def valid (a d : ZFSet.{u}) := ∀ l x, ZFSet.pair l x ∈ d → allowed a d l x

def generated (W : Set ZFSet.{u}) (a x : ZFSet.{u}) := ∃ d ∈ W, ∃ l ∈ W,
  ZFSet.pair l x ∈ d ∧ valid a d

private theorem allowed_mono {a d e l x : ZFSet.{u}} (hd : d ⊆ e) (h : allowed a d l x) :
    allowed a e l x := by
  rcases h with h | h | ⟨y,z,t,⟨i,hi,hy⟩,⟨j,hj,hz⟩,⟨m,hm,ht⟩,he⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨y,z,t,⟨i,hi,hd hy⟩,⟨j,hj,hd hz⟩,⟨m,hm,hd ht⟩,he⟩)

private theorem mem_rud_of_generated {W : Set ZFSet.{u}} {a x : ZFSet.{u}} (h : generated W a x) : x ∈ rud a := by
  obtain ⟨d,hd,l,hlW,hl,ok⟩ := h
  clear hlW hd
  induction l using ZFSet.inductionOn generalizing x with
  | h l ih =>
    rcases ok l x hl with he | hx | ⟨y,z,t,⟨i,hi,hy⟩,⟨j,hj,hz⟩,⟨m,hm,ht⟩,k,rfl⟩
    · exact subset_closure _ (ZFSet.mem_insert_iff.2 (Or.inl he))
    · exact subset_closure _ (ZFSet.mem_insert_iff.2 (Or.inr hx))
    · exact (of_closed (closure_closed (Insert.insert a a))) k (ih i hi hy) (ih j hj hz) (ih m hm ht)

private theorem generated_base {W : Set ZFSet.{u}} (closed : Closed W) {a x : ZFSet.{u}}
    (ha : a ∈ W) (hx : x ∈ W) (h : x = a ∨ x ∈ a) : generated W a x := by
  let d : ZFSet := {ZFSet.pair a x}
  have hd : d ∈ W := by simpa [d] using closed.pair (closed.pairCode ha hx) (closed.pairCode ha hx)
  refine ⟨d,hd,a,ha,ZFSet.mem_singleton.2 rfl,?_⟩
  intro i y hy
  have e := ZFSet.pair_inj.1 (ZFSet.mem_singleton.1 hy)
  exact h.elim (fun he => Or.inl (e.2.trans he)) (fun hz => Or.inr (Or.inl (e.2.symm ▸ hz)))

private theorem generated_eval {W : Set ZFSet.{u}} (closed : Closed W) {a y z t : ZFSet.{u}} (k : Basis)
    (hy : generated W a y) (hz : generated W a z) (ht : generated W a t)
    (hyW : y ∈ W) (hzW : z ∈ W) (htW : t ∈ W) : generated W a (k.eval y z t) := by
  obtain ⟨b,hb,i,hi,hby,bok⟩ := hy
  obtain ⟨c,hc,j,hj,hcz,cok⟩ := hz
  obtain ⟨e,he,m,hm,het,eok⟩ := ht
  let l := Insert.insert i ({j,m} : ZFSet)
  let x := k.eval y z t
  let d := Insert.insert (ZFSet.pair l x) ((b ∪ c) ∪ e)
  have hl := closed.insert hi (closed.pair hj hm)
  have hD := closed.insert (closed.pairCode hl (of_closed closed k hyW hzW htW)) (closed.binaryUnion (closed.binaryUnion hb hc) he)
  have mem (p : ZFSet) : p ∈ d ↔ p = ZFSet.pair l x ∨ (p ∈ b ∨ p ∈ c) ∨ p ∈ e := by
    simp only [d,ZFSet.mem_insert_iff,ZFSet.mem_union]
  have leB : b ⊆ d := fun {p} h => (mem p).2 (Or.inr (Or.inl (Or.inl h)))
  have leC : c ⊆ d := fun {p} h => (mem p).2 (Or.inr (Or.inl (Or.inr h)))
  have leE : e ⊆ d := fun {p} h => (mem p).2 (Or.inr (Or.inr h))
  refine ⟨d,hD,l,hl,(mem _).2 (Or.inl rfl),?_⟩
  intro n s h
  rcases (mem _).1 h with h | (h | h) | h
  · obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.1 h
    exact Or.inr (Or.inr ⟨y,z,t,⟨i,by simp [l],leB hby⟩,⟨j,by simp [l],leC hcz⟩,
      ⟨m,by simp [l],leE het⟩,k,rfl⟩)
  · exact allowed_mono leB (bok n s h)
  · exact allowed_mono leC (cok n s h)
  · exact allowed_mono leE (eok n s h)

theorem generated_iff {W : Set ZFSet.{u}} (hw : Transitive W) (closed : Closed W)
    {a x : ZFSet.{u}} (ha : a ∈ W) : generated W a x ↔ x ∈ rud a := by
  refine ⟨mem_rud_of_generated,fun h => ?_⟩
  let S : Set ZFSet := fun z => z ∈ W ∧ generated W a z
  have base : (Insert.insert a a).toSet ⊆ S := by
    intro z hz
    rcases ZFSet.mem_insert_iff.1 hz with rfl | hz
    · exact ⟨ha,generated_base closed ha ha (Or.inl rfl)⟩
    · exact ⟨hw ha hz,generated_base closed ha (hw ha hz) (Or.inr hz)⟩
  have hs : Closed S := (closed_iff ⟨a,base (ZFSet.mem_insert_iff.2 (Or.inl rfl))⟩).2 fun k _ _ _ hy hz ht =>
    ⟨of_closed closed k hy.1 hz.1 ht.1,generated_eval closed k hy.2 hz.2 ht.2 hy.1 hz.1 ht.1⟩
  exact (closure_least hs base h).2

end Basis
end
end Square.Jensen
