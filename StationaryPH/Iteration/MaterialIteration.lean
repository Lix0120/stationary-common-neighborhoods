import StationaryPH.Iteration.MaterialPredicates

namespace Threading.GroupIn.Presentation
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets Levy
universe u
noncomputable section
open scoped Classical
variable {V : Set ZFSet.{u}} {X Y : Type u}

abbrev nc (n : N.{u}) : ZFSet.{u} := natCode n.down

theorem nat_mem (W : ZFCMinus V) (n : ℕ) : natCode.{u} n ∈ V :=
  (naturals W).mem W ⟨n⟩

theorem successorTable (W : ZFCMinus V) :
    graph natCode.{u} (fun n => natCode (n+1)) ∈ V := by
  let Q := naturals W
  have h := W.termImage_mem Q.carrier ((Term.input (W := V) (v := Q.code)).pair (.insert .input .input))
  have eq : ZFSet.range (fun n : N.{u} => ZFSet.pair (Q.code n) (insert (Q.code n) (Q.code n))) =
      graph natCode.{u} (fun n => natCode (n+1)) := by
    ext z; rw [graph,ZFSet.mem_range,ZFSet.mem_range]
    exact ⟨fun ⟨i,h⟩ => ⟨i.down,h⟩,fun ⟨i,h⟩ => ⟨⟨i⟩,h⟩⟩
  exact eq ▸ h

@[simp] theorem naturals_code (W : ZFCMinus V) (n : N.{u}) :
    (naturals W).code n = natCode n.down := rfl

/-- The graph of finite iteration, with its initial point as a parameter. -/
theorem iterateTable (D : Presentation V X) (W : ZFCMinus V) (pw : HasPowerSet V)
    (F : X → X) (table : graph D.code (D.code ∘ F) ∈ V)
    (f : ℕ → X → X) (zero : ∀ x, f 0 x = x) (succ : ∀ n x, f (n+1) x = F (f n x)) :
    graph (prodCode nc D.code) (fun t : N × X => D.code (f t.1.down t.2)) ∈ V := by
  let Q := naturals W
  let C := (Q.prod D W).prod D W
  let P := powerIn V (ZFSet.prod ZFSet.omega (ZFSet.range D.code))
  let R := groundSet P (pw _ (W.prod_mem W.infinity D.carrier))
  let K := C.prod R W
  let k := Term.input (W := V) (v := K.code)
  let g := graph D.code (D.code ∘ F)
  let S := graph natCode.{u} (fun n => natCode (n+1))
  have init := K.eqPred W (k.second.app (.param (nat_mem W 0))) k.first.first.second
  have stop := K.eqPred W (k.second.app k.first.first.first) k.first.second
  let a := Term.input (W := V) (v := (K.prod Q W).code)
  have next := K.allPred Q W ((K.prod Q W).eqPred W
    (a.first.second.app ((Term.param (show S ∈ V from successorTable W)).app a.second))
    ((Term.param (show g ∈ V from table)).app (a.first.second.app a.second)))
  have cases := C.exPred R W (K.andPred W (K.andPred W init stop) next)
  let good (t : (N × X) × X) (r : Shrink.{u} P.toSet) :=
    (valueAt (R.code r) (natCode 0) = D.code t.1.2 ∧ valueAt (R.code r) (natCode t.1.1.down) = D.code t.2) ∧
      ∀ i : N.{u}, valueAt (R.code r) (natCode (i.down+1)) = valueAt g (valueAt (R.code r) (natCode i.down))
  have cs : C.Pred (fun t => ∃ r, good t r) := by
    simpa only [good,K,C,Q,prod_code,firstCoord_pair,secondCoord_pair,naturals_code,S,
      valueAt_graph (f := fun n => natCode.{u} (n+1)) Coding.natCode_injective] using cases
  have iff_good (t : (N.{u} × X) × X) : (∃ r, good t r) ↔ f t.1.1.down t.1.2 = t.2 := by
    constructor
    · rintro ⟨r,h,rec⟩
      have it (n : ℕ) : valueAt (R.code r) (natCode n) = D.code (f n t.1.2) := by
        induction n with
        | zero => simpa only [zero] using h.1
        | succ n ih =>
          rw [rec ⟨n⟩,ih,succ]
          exact valueAt_graph (f := D.code ∘ F) D.code.injective _
      exact D.code.injective ((it _).symm.trans h.2)
    · intro h
      let φ (n : ℕ) := D.code (f n t.1.2)
      let r := graph natCode φ
      have rV : r ∈ V := W.iteration_mem ⟨D.code t.1.2,D.mem W _⟩ ⟨g,table⟩ φ (by simp [φ,zero]) (fun n => by
        exact (congrArg D.code (succ n t.1.2)).trans (valueAt_graph (f := D.code ∘ F) D.code.injective _).symm)
      have rp : r ∈ P := mem_powerIn.2 ⟨?_,rV⟩
      · let z := equivShrink _ (⟨r,rp⟩ : P.toSet)
        have zr : R.code z = r := congrArg Subtype.val ((equivShrink _).symm_apply_apply _)
        have ev (n : ℕ) : valueAt (R.code z) (natCode n) = φ n := by rw [zr]; exact valueAt_graph (f := φ) Coding.natCode_injective n
        exact ⟨z,⟨(ev 0).trans (congrArg D.code (zero _)),(ev _).trans (congrArg D.code h)⟩,fun i => by
          rw [ev,ev]; exact (congrArg D.code (succ _ _)).trans (valueAt_graph (f := D.code ∘ F) D.code.injective _).symm⟩
      · intro z hz
        obtain ⟨n,rfl⟩ := ZFSet.mem_range.1 hz
        exact ZFSet.pair_mem_prod.2 ⟨range_natCode_omega ▸ ZFSet.mem_range.2 ⟨n,rfl⟩,ZFSet.mem_range.2 ⟨_,rfl⟩⟩
  have eq : subsetCode C.code {t | ∃ r, good t r} =
      graph (prodCode nc D.code) (fun t : N × X => D.code (f t.1.down t.2)) := by
    ext z; rw [mem_subsetCode,graph,ZFSet.mem_range]
    constructor
    · rintro ⟨⟨t,y⟩,h,rfl⟩; exact ⟨t,congrArg (ZFSet.pair _) (congrArg D.code ((iff_good (t,y)).1 h))⟩
    · rintro ⟨t,rfl⟩; exact ⟨(t,_),(iff_good _).2 rfl,rfl⟩
  exact eq ▸ cs

end
end Threading.GroupIn.Presentation
