import StationaryPH.Iteration.ForcedSecondLift
import StationaryPH.Iteration.CollapseCoordinate

namespace Forcing.SetFormula
open Set
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {P : Type u} [Small.{u} M]

/-- Name codes in M give a small type of values in M[G]. -/
theorem small_extension (w : P → ZFSet.{u}) (hw : Function.Injective w) (G : Set P) : Small.{u} (extension M w G) := by
  let code (a : extension M w G) : M := ⟨a.2.choose.code w,a.2.choose_spec.1⟩
  apply small_of_injective (f := code)
  intro a b eq
  have ev := Name.val_eq_of_code_eq w hw G (congrArg Subtype.val eq)
  exact Subtype.ext (a.2.choose_spec.2.symm.trans (ev.trans b.2.choose_spec.2))

end
end Forcing.SetFormula

namespace Threading.Material
open Set Cardinal Extraction Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {κ ν : Cardinal.{u}} {M N : Set ZFSet.{u}} (E : Levy.Embedding ν κ M N)
variable {A : Type u} [AddCommGroup A]

/-- Countable closure of the auxiliary product in Lemma 7.4. -/
theorem auxiliary_closed (hm : ν.IsRegular) (hu : ℵ₁ ≤ ν) (hr : κ.IsRegular) (cl : ClosedSequences N ℵ₁)
    {Φ : Threading.Total κ.ord.toType A} (hΦ : TwoCoherent Φ) :
    ClosedBelow (ℵ₁ : Cardinal.{u}) (univ : Set ((Thread Φ × E.tailCut.P.Condition) × E.tailCut.Q.Condition)) := by
  have qS := E.tailCut.factors_mem (E.cut.factors_mem (E.image_ground ▸ (E.j ⟨_,E.ground_mem⟩).2)).2
  have c := Levy.internallyClosed E.target hm E.tailCut.l E.tailCut.m
  have q := Levy.internallyClosed E.target hm E.tailCut.m E.tailCut.h
  let pc := E.tailCut.P.posetIn E.target qS.1
  let pq := E.tailCut.Q.posetIn E.target qS.2
  have co := closedBelow_alephOne_of_omega (Thread.countably_closed hr (E.infinite.trans_lt E.lt) hΦ)
  intro δ hδ hlen f anti _
  obtain ⟨a,_,ha⟩ := co δ hδ hlen (fun i => (f i).1.1) (fun _ _ h => (anti h).1.1) (by simp)
  obtain ⟨b,hb⟩ := c δ hδ (hlen.trans_le (ord_le_ord.2 hu)) (fun i => (f i).1.2)
    (cl δ hlen _ (fun _ => pc.conditions _)) (fun _ _ h => (anti h).1.2)
  obtain ⟨d,hd⟩ := q δ hδ (hlen.trans_le (ord_le_ord.2 hu)) (fun i => (f i).2)
    (cl δ hlen _ (fun _ => pq.conditions _)) (fun _ _ h => (anti h).2)
  exact ⟨((a,b),d),trivial,fun i => ⟨⟨ha i,hb i⟩,hd i⟩⟩

end
end Threading.Material
