import StationaryPH.Iteration.MaterialArithmetic

namespace Threading.GroupIn.Presentation
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets Levy
universe u
noncomputable section
open scoped Classical
variable {V : Set ZFSet.{u}} {X : Type u}
variable (D : Presentation V X) (W : ZFCMinus V) (pw : HasPowerSet V)

def intCode : ℤ → ℕ
  | .ofNat n => n+n
  | .negSucc n => n+n+1

theorem intCode_injective : Function.Injective intCode := by
  intro a b h; cases a <;> cases b <;> simp_all [intCode] <;> omega

theorem intCode_surjective : Function.Surjective intCode := by
  intro a; by_cases h : a%2 = 0
  · exact ⟨Int.ofNat (a/2),by simp only [intCode]; omega⟩
  · exact ⟨Int.negSucc (a/2),by simp only [intCode]; omega⟩

private def number (b : Bool) (n : ℕ) : ℤ := if b then Int.negSucc n else Int.ofNat n
private def pos (b : Bool) (n : ℕ) := if b then 0 else n
private def neg (b : Bool) (n : ℕ) := if b then n+1 else 0

private theorem sub_iff (i j k : Bool) (x y z : ℕ) :
    number i x - number j y = number k z ↔ pos i x + neg j y + neg k z = neg i x + pos j y + pos k z := by
  cases i <;> cases j <;> cases k <;> simp [number,pos,neg,Int.negSucc_eq] <;> omega

include W in
private theorem posTerm (i : Bool) {f : X → ℕ} (tf : D.NatTerm f) :
    D.NatTerm (fun x => pos i (f x)) := by
  cases i
  · exact tf
  · exact .param (nat_mem W 0)

include W in
private theorem negTerm (i : Bool) {f : X → ℕ} (tf : D.NatTerm f) :
    D.NatTerm (fun x => neg i (f x)) := by
  cases i
  · exact .param (nat_mem W 0)
  · exact tf.insert tf

include W pw in
private theorem signedTerm (i : Bool) {f : X → ℕ} (tf : D.NatTerm f) :
    D.NatTerm (fun x => intCode (number i (f x))) := by
  have twice := D.addTerm W pw tf tf
  cases i
  · exact twice
  · exact twice.insert twice

include W in
private theorem exBool {P : X → Bool → Prop} (h : ∀ b, D.Pred (fun x => P x b)) :
    D.Pred (fun x => ∃ b, P x b) := by
  have e (x : X) : (P x false ∨ P x true) ↔ ∃ b, P x b :=
    ⟨fun h => h.elim (fun a => ⟨false,a⟩) (fun a => ⟨true,a⟩),fun ⟨b,h⟩ => by cases b; exact Or.inl h; exact Or.inr h⟩
  simpa only [e] using D.orPred W (h false) (h true)

def intDiff (a b c : ℕ) := ∃ x y : ℤ, intCode x = a ∧ intCode y = b ∧ intCode (x-y) = c

include W pw in
theorem intDiffPred {a b c : X → ℕ} (ta : D.NatTerm a) (tb : D.NatTerm b) (tc : D.NatTerm c) :
    D.Pred (fun x => intDiff (a x) (b x) (c x)) := by
  let Q := naturals W
  let E := (Q.prod Q W).prod Q W
  let T := D.prod E W
  let mags := D.right E W
  have ma : T.NatTerm (fun x => x.2.1.1.down) := by
    simpa only [E,prod_code,firstCoord_pair,Q,naturals_code] using mags.first.first
  have mb : T.NatTerm (fun x => x.2.1.2.down) := by
    simpa only [E,prod_code,firstCoord_pair,secondCoord_pair,Q,naturals_code] using mags.first.second
  have mc : T.NatTerm (fun x => x.2.2.down) := by
    simpa only [E,prod_code,secondCoord_pair,Q,naturals_code] using mags.second
  let R (x : X) (i j k : Bool) (z : (N.{u} × N.{u}) × N.{u}) :=
    intCode (number i z.1.1.down) = a x ∧ intCode (number j z.1.2.down) = b x ∧
    intCode (number k z.2.down) = c x ∧
    pos i z.1.1.down + neg j z.1.2.down + neg k z.2.down = neg i z.1.1.down + pos j z.1.2.down + pos k z.2.down
  have signs (i j k : Bool) : D.Pred (fun x => ∃ z, R x i j k z) := by
    apply D.exPred E W (P := fun t => R t.1 i j k t.2)
    refine T.andPred W (T.eqNat W (T.signedTerm W pw i ma) (ta.subst Prod.fst (D.left E W))) ?_
    refine T.andPred W (T.eqNat W (T.signedTerm W pw j mb) (tb.subst Prod.fst (D.left E W))) ?_
    refine T.andPred W (T.eqNat W (T.signedTerm W pw k mc) (tc.subst Prod.fst (D.left E W))) ?_
    exact T.eqNat W (T.addTerm W pw (T.addTerm W pw (T.posTerm W i ma) (T.negTerm W j mb)) (T.negTerm W k mc))
      (T.addTerm W pw (T.addTerm W pw (T.negTerm W i ma) (T.posTerm W j mb)) (T.posTerm W k mc))
  have h := D.exBool W fun i => D.exBool W fun j => D.exBool W fun k => signs i j k
  have rep (t : ℤ) : ∃ i n, number i n = t := by
    cases t with
    | ofNat n => exact ⟨false,n,rfl⟩
    | negSucc n => exact ⟨true,n,rfl⟩
  have e (x : X) : (∃ i j k z, R x i j k z) ↔ intDiff (a x) (b x) (c x) := by
    constructor
    · rintro ⟨i,j,k,⟨⟨s,t⟩,r⟩,h₁,h₂,h₃,hs⟩
      exact ⟨_,_,h₁,h₂,(congrArg intCode ((sub_iff i j k ..).2 hs)).trans h₃⟩
    · rintro ⟨s,t,hs,ht,hr⟩
      obtain ⟨i,m,em⟩ := rep s
      obtain ⟨j,n,en⟩ := rep t
      obtain ⟨k,r,er⟩ := rep (s-t)
      exact ⟨i,j,k,((⟨m⟩,⟨n⟩),⟨r⟩),em ▸ hs,en ▸ ht,er ▸ hr,(sub_iff ..).1 (by rw [em,en,er])⟩
  simpa only [e] using h

end
end Threading.GroupIn.Presentation
