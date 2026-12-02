import StationaryPH.Square.AuxiliaryHistory

namespace Square.Jensen
open Set
universe u
noncomputable section

/-- The rudimentary truth function of a bounded membership formula. -/
def Delta.test {ι : Type} (d : Term ι) : Delta ι → Term ι
  | .mem i j => (Term.var i).testMem (.var j)
  | .neg φ => d.neg (φ.test d)
  | .conj φ ψ => (φ.test d).inter (ψ.test d)
  | .all i φ => d.neg (.union (.var i) (d.lift.neg (φ.test d.lift)))

theorem Delta.mem_test {ι : Type} (φ : Delta ι) (d : Term ι) (v : ι → ZFSet.{u}) :
    ∅ ∈ (φ.test d).eval v ↔ φ.eval v := by
  induction φ with
  | mem => exact Term.mem_testMem _ _ _
  | neg φ ih => exact (Term.mem_neg _ _ _).trans (not_congr (ih _ _))
  | conj φ ψ ih jh => exact (Term.mem_inter _ _ _ _).trans (and_congr (ih _ _) (jh _ _))
  | all i φ ih =>
    simp only [Delta.test,Term.mem_neg,Term.mem_eval_union,Term.mem_neg,not_exists,not_and,not_not]
    exact forall_congr' fun z => forall_congr' fun _ => ih _ _

/-- Bounded separation on a rudimentary term. -/
def Term.separate {ι : Type} (a : Term ι) (φ : Delta (Option ι)) : Term ι :=
  .union a (.union (a.lift.one.inter (φ.test a.lift)) (Term.bound.lift.singleton))

theorem Term.mem_separate {ι : Type} (a : Term ι) (φ : Delta (Option ι)) (v : ι → ZFSet.{u})
    (z : ZFSet.{u}) : z ∈ (a.separate φ).eval v ↔ z ∈ a.eval v ∧ φ.eval (env v z) := by
  simp only [separate,mem_eval_union,mem_inter,eval_one,ZFSet.mem_singleton,eval_singleton,eval_lift]
  constructor
  · rintro ⟨x,hx,y,⟨rfl,h⟩,rfl⟩
    exact ⟨hx,(φ.mem_test _ _).1 h⟩
  · rintro ⟨hz,h⟩
    exact ⟨z,hz,∅,⟨rfl,(φ.mem_test _ _).2 h⟩,rfl⟩

theorem Term.separation {ι : Type} (a : Term ι) {P : (Option ι → ZFSet.{u}) → Prop} (h : Bounded P) :
    ∃ b : Term ι, ∀ v z, z ∈ b.eval v ↔ z ∈ a.eval v ∧ P (env v z) :=
  ⟨a.separate h.choose,fun v z => (a.mem_separate _ v z).trans (and_congr_right' (h.choose_spec _))⟩

end
end Square.Jensen
