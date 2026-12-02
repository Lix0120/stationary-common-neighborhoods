import StationaryPH.Iteration.MaterialIntegers
import StationaryPH.Threading.AllCoefficients

namespace Threading.GroupIn.Cyclic
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets Levy Presentation
universe u
noncomputable section
open scoped Classical

abbrev Index := ULift.{u} CyclicIndex
abbrev Fiber (i : Index.{u}) := ULift.{u} (CyclicGroup i.down)

def numberCode : (n : ℕ) → ZMod n → ℕ
  | 0 => intCode
  | _+1 => Fin.val

theorem numberCode_injective (n : ℕ) : Function.Injective (numberCode n) := by
  cases n
  · exact intCode_injective
  · exact Fin.val_injective

theorem numberCode_zero (n : ℕ) : numberCode n 0 = 0 := by cases n <;> rfl

theorem numberCode_range (n a : ℕ) : (∃ x : ZMod n, numberCode n x = a) ↔ (n = 0 ∨ a < n) := by
  cases n with
  | zero => exact ⟨fun _ => Or.inl rfl,fun _ => intCode_surjective a⟩
  | succ n =>
    exact ⟨fun ⟨x,e⟩ => Or.inr (e ▸ (show (x : Fin (n+1)).val < n+1 from x.isLt)),
      fun h => ⟨⟨a,h.resolve_left (Nat.succ_ne_zero _)⟩,rfl⟩⟩

def finiteDiff (n a b c : ℕ) := a < n ∧ b < n ∧ c < n ∧ (a = c+b ∨ a+n = c+b)

theorem finite_diff_iff {n : ℕ} (x y z : Fin (n+1)) :
    x-y = z ↔ (x.val = z.val+y.val ∨ x.val+(n+1) = z.val+y.val) := by
  rw [sub_eq_iff_eq_add,Fin.ext_iff,Fin.val_add_eq_ite]
  split_ifs <;> omega

theorem numberCode_sub (n a b c : ℕ) :
    (∃ x y : ZMod n, numberCode n x = a ∧ numberCode n y = b ∧ numberCode n (x-y) = c) ↔
      (n = 0 ∧ intDiff a b c) ∨ finiteDiff n a b c := by
  cases n with
  | zero =>
    simp only [true_and,finiteDiff,Nat.not_lt_zero,false_and,or_false]
    rfl
  | succ n =>
    simp only [Nat.succ_ne_zero,false_and,false_or]
    constructor
    · rintro ⟨x,y,rfl,rfl,rfl⟩
      let z : Fin (n+1) := x-y
      exact ⟨x.isLt,y.isLt,z.isLt,(finite_diff_iff x y z).1 rfl⟩
    · rintro ⟨ha,hb,hc,eq⟩
      let x : Fin (n+1) := ⟨a,ha⟩
      let y : Fin (n+1) := ⟨b,hb⟩
      let z : Fin (n+1) := ⟨c,hc⟩
      exact ⟨x,y,rfl,rfl,congrArg Fin.val ((finite_diff_iff x y z).2 eq)⟩

def indexCode : Index.{u} ↪ ZFSet.{u} :=
  ⟨fun i => natCode i.down.val,Coding.natCode_injective.comp (Subtype.val_injective.comp ULift.down_injective)⟩

def fiberCode (i : Index.{u}) : Fiber i ↪ ZFSet.{u} :=
  ⟨fun x => natCode (numberCode i.down.val x.down),Coding.natCode_injective.comp ((numberCode_injective _).comp ULift.down_injective)⟩

theorem fiberCode_zero (i : Index.{u}) : fiberCode i 0 = ∅ := by
  change natCode (numberCode i.down.val 0) = ∅
  rw [numberCode_zero]; rfl

variable {V : Set ZFSet.{u}} {X : Type u}
variable (D : Presentation V X) (W : ZFCMinus V) (pw : HasPowerSet V)

include W pw

theorem indexPred {n : X → ℕ} (tn : D.NatTerm n) : D.Pred (fun x => n x = 0 ∨ (n x).Prime) :=
  D.orPred W (D.eqNat W tn (.param (nat_mem W 0))) (D.primeNat W pw tn)

theorem finiteDiffPred {n a b c : X → ℕ} (tn : D.NatTerm n) (ta : D.NatTerm a) (tb : D.NatTerm b) (tc : D.NatTerm c) :
    D.Pred (fun x => finiteDiff (n x) (a x) (b x) (c x)) :=
  D.andPred W (D.ltNat W ta tn) (D.andPred W (D.ltNat W tb tn) (D.andPred W (D.ltNat W tc tn)
    (D.orPred W (D.eqNat W ta (D.addTerm W pw tc tb)) (D.eqNat W (D.addTerm W pw ta tn) (D.addTerm W pw tc tb)))))

theorem diffPred {n a b c : X → ℕ} (tn : D.NatTerm n) (ta : D.NatTerm a) (tb : D.NatTerm b) (tc : D.NatTerm c) :
    D.Pred (fun x => ∃ v w : ZMod (n x), numberCode _ v = a x ∧ numberCode _ w = b x ∧ numberCode _ (v-w) = c x) := by
  simp_rw [numberCode_sub]
  exact D.orPred W (D.andPred W (D.eqNat W tn (.param (nat_mem W 0))) (D.intDiffPred W pw ta tb tc)) (finiteDiffPred D W pw tn ta tb tc)

end
end Threading.GroupIn.Cyclic
