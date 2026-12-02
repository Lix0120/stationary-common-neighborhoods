import StationaryPH.Iteration.GroupSum

namespace Threading.GroupIn
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets Levy
universe u
noncomputable section
open scoped Classical
variable {V : Set ZFSet.{u}} {X Y Z : Type u}

structure Presentation (V : Set ZFSet.{u}) (X : Type u) where
  code : X ↪ ZFSet.{u}
  carrier : ZFSet.range code ∈ V

namespace Presentation
variable (D : Presentation V X) (E : Presentation V Y)
abbrev Pred (R : X → Prop) := subsetCode D.code {x | R x} ∈ V
abbrev TermOf (f : X → ZFSet.{u}) := Term V D.code f
theorem mem (W : ZFCMinus V) (x : X) : D.code x ∈ V := W.transitive D.carrier (ZFSet.mem_range.2 ⟨x,rfl⟩)

def prod (W : ZFCMinus V) : Presentation V (X × Y) :=
  ⟨⟨prodCode D.code E.code,prodCode_injective D.code.injective E.code.injective⟩,
    (range_prodCode _ _).symm ▸ W.prod_mem D.carrier E.carrier⟩

@[simp] theorem prod_code (W : ZFCMinus V) (t : X × Y) :
    (D.prod E W).code t = ZFSet.pair (D.code t.1) (E.code t.2) := rfl

theorem left (W : ZFCMinus V) : (D.prod E W).TermOf (fun p => D.code p.1) := by
  simpa only [TermOf,prod_code,firstCoord_pair] using (Term.input (W := V) (v := (D.prod E W).code)).first

theorem right (W : ZFCMinus V) : (D.prod E W).TermOf (fun p => E.code p.2) := by
  simpa only [TermOf,prod_code,secondCoord_pair] using (Term.input (W := V) (v := (D.prod E W).code)).second

theorem eqPred (W : ZFCMinus V) {f g : X → ZFSet.{u}} (hf : D.TermOf f) (hg : D.TermOf g) : D.Pred (fun x => f x = g x) :=
  W.separationReplacement.sep_eq D.carrier hf hg

theorem memPred (W : ZFCMinus V) {f g : X → ZFSet.{u}} (hf : D.TermOf f) (hg : D.TermOf g) : D.Pred (fun x => f x ∈ g x) :=
  W.separationReplacement.sep_mem D.carrier hf hg

theorem notPred (W : ZFCMinus V) {P : X → Prop} (p : D.Pred P) : D.Pred (fun x => ¬P x) := by
  change subsetCode D.code {x | ¬P x} ∈ V
  rw [show {x | ¬P x} = ((univ : Set X) \ {x | P x}) by ext; simp]
  rw [subsetCode_diff D.code.injective,←range_eq_subsetCode]
  exact W.diff_mem D.carrier p

theorem orPred (W : ZFCMinus V) {P R : X → Prop} (p : D.Pred P) (r : D.Pred R) : D.Pred (fun x => P x ∨ R x) := by
  change subsetCode D.code ({x | P x} ∪ {x | R x}) ∈ V
  rw [subsetCode_union,←ZFSet.sUnion_pair]
  exact W.union_mem (W.pair_mem p r)

theorem andPred (W : ZFCMinus V) {P R : X → Prop} (p : D.Pred P) (r : D.Pred R) : D.Pred (fun x => P x ∧ R x) := by
  have h := D.notPred W (D.orPred W (D.notPred W p) (D.notPred W r))
  simpa only [not_or,not_not] using h

theorem exPred (W : ZFCMinus V) {P : X × Y → Prop} (p : (D.prod E W).Pred P) : D.Pred (fun x => ∃ y, P (x,y)) := by
  let T := {t : X × Y | P t}
  let w (t : T) := (D.prod E W).code t.1
  have H := W.termImage_mem (v := w) p (Term.first .input)
  have eq : ZFSet.range (fun t : T => firstCoord (w t)) = subsetCode D.code {x | ∃ y, P (x,y)} := by
    ext z; rw [ZFSet.mem_range,mem_subsetCode]
    constructor
    · rintro ⟨⟨⟨x,y⟩,h⟩,e⟩; exact ⟨x,⟨y,h⟩,by simpa only [w,prod_code,firstCoord_pair] using e⟩
    · rintro ⟨x,⟨y,h⟩,rfl⟩; exact ⟨⟨(x,y),h⟩,firstCoord_pair ..⟩
  change subsetCode D.code {x | ∃ y, P (x,y)} ∈ V
  exact eq ▸ H

theorem allPred (W : ZFCMinus V) {P : X × Y → Prop} (p : (D.prod E W).Pred P) : D.Pred (fun x => ∀ y, P (x,y)) := by
  have h := D.notPred W (D.exPred E W ((D.prod E W).notPred W p))
  simpa only [not_exists,not_not] using h

theorem restrictImage {P : X → Prop} (W : ZFCMinus V) (p : D.Pred P) {f : X → ZFSet.{u}} (hf : D.TermOf f) :
    ZFSet.range (fun t : {x // P x} => f t.1) ∈ V :=
  W.termImage_mem (v := fun t : {x // P x} => D.code t.1) p (hf.subst Subtype.val .input)

theorem pullPred {P : Y → Prop} (W : ZFCMinus V) (p : E.Pred P) {f : X → Y} (hf : D.TermOf (E.code ∘ f)) : D.Pred (P ∘ f) := by
  have h := D.memPred W hf (.param p)
  simpa only [Function.comp_apply,val_mem_subsetCode E.code.injective,mem_setOf_eq] using h

def groundSet (d : ZFSet.{u}) (hd : d ∈ V) : Presentation V (Shrink.{u} d.toSet) where
  code := ⟨groundElement d,Subtype.val_injective.comp (equivShrink d.toSet).symm.injective⟩
  carrier := (range_groundElement d).symm ▸ hd

abbrev N := ULift.{u} ℕ
def naturals (W : ZFCMinus V) : Presentation V N.{u} where
  code := ⟨natCode ∘ ULift.down,Coding.natCode_injective.comp ULift.down_injective⟩
  carrier := by
    have h : ZFSet.range (natCode.{u} ∘ ULift.down : N.{u} → ZFSet.{u}) = ZFSet.omega := by
      rw [←range_natCode_omega]; ext z; rw [ZFSet.mem_range,ZFSet.mem_range]
      exact ⟨fun ⟨i,hi⟩ => ⟨i.down,hi⟩,fun ⟨i,hi⟩ => ⟨⟨i⟩,hi⟩⟩
    exact h.symm ▸ W.infinity

end Presentation
end
end Threading.GroupIn
