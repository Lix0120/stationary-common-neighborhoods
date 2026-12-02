import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Order.Interval.Set.Basic

namespace Collapse

open Set Cardinal
universe u
variable {I : Type u} [LinearOrder I] {K : Type u}

/-- Restrictions of the nodes of a tree to earlier levels. -/
structure Tree (I : Type u) [LinearOrder I] where
  Node : I → Type u
  res : ∀ {i j}, i ≤ j → Node j → Node i
  refl : ∀ {i} (t : Node i), res le_rfl t = t
  comp : ∀ {i j k} (h : i ≤ j) (k' : j ≤ k) (t : Node k), res h (res k' t) = res (h.trans k') t

namespace Tree
variable (T : Tree I)

def History (a : I) := {f : (j : Iio a) → T.Node j.val //
  ∀ (j k : Iio a) (h : j.val ≤ k.val), T.res h (f k) = f j}

def history {a : I} (t : T.Node a) : T.History a :=
  ⟨fun j => T.res j.prop.le t,fun _ k hj => T.comp hj k.prop.le t⟩

abbrev Fiber {a : I} (h : T.History a) := {t : T.Node a // T.history t = h}

variable {T}
def cutSeq {i j : I} (h : i ≤ j) (f : Iic j → K) : Iic i → K := fun x => f ⟨x.val,x.prop.trans h⟩

variable (label : {a : I} → T.Node a → K)

noncomputable def labeled {a : I} (t : T.Node a) : Iic a → K := fun j => label (T.res j.prop t)

theorem labeled_res {i j : I} (h : i ≤ j) (t : T.Node j) :
    labeled label (T.res h t) = cutSeq h (labeled label t) := by
  funext x
  exact congrArg (label) (T.comp x.prop h t)

variable (bij : ∀ a (h : T.History a), Function.Bijective (fun t : T.Fiber h => label t.val))

include bij in
theorem labeled_injective [WellFoundedLT I] (a : I) : Function.Injective (labeled label (a := a)) := by
  induction a using (wellFounded_lt (α := I)).induction with
  | h a ih =>
    intro t s he
    have same : T.history t = T.history s := by
      apply Subtype.ext
      funext j
      apply ih j.val j.prop
      exact (labeled_res label j.prop.le t).trans ((congrArg (cutSeq j.prop.le) he).trans (labeled_res label j.prop.le s).symm)
    have ht : label t = label s := by
      simpa only [labeled,T.refl] using congrFun he (⟨a,le_rfl⟩ : Iic a)
    exact congrArg Subtype.val ((bij a (T.history t)).injective (a₁ := ⟨t,rfl⟩) (a₂ := ⟨s,same.symm⟩) ht)

include bij in
theorem labeled_surjective [WellFoundedLT I] (a : I) : Function.Surjective (labeled label (a := a)) := by
  induction a using (wellFounded_lt (α := I)).induction with
  | h a ih =>
    intro f
    let val (j : Iio a) := (ih j.val j.prop (cutSeq j.prop.le f)).choose
    have hv (j : Iio a) : labeled label (val j) = cutSeq j.prop.le f := (ih _ j.prop _).choose_spec
    have comp (j k : Iio a) (h : j.val ≤ k.val) : T.res h (val k) = val j := by
      apply labeled_injective label bij
      rw [labeled_res,hv,hv]
      rfl
    let H : T.History a := ⟨val,comp⟩
    obtain ⟨t,ht⟩ := (bij a H).surjective (f ⟨a,le_rfl⟩)
    refine ⟨t.val,?_⟩
    funext j
    rcases lt_or_eq_of_le j.prop with h | h
    · let k : Iio a := ⟨j.val,h⟩
      have hr : T.res j.prop t.val = val k := congrArg (fun z : T.History a => z.val k) t.prop
      have he := congrFun (hv k) (⟨k.val,le_rfl⟩ : Iic k.val)
      simpa only [labeled,hr,T.refl,cutSeq] using he
    · have hj : j = (⟨a,le_rfl⟩ : Iic a) := Subtype.ext h
      subst j
      simpa only [labeled,T.refl] using ht

/-- If every branch below a level has κ immediate extensions at the level, the tree is
levelwise isomorphic to the tree of sequences on κ. The isomorphisms preserve restriction. -/
noncomputable def labeledEquiv [WellFoundedLT I] (a : I) : T.Node a ≃ (Iic a → K) :=
  Equiv.ofBijective (labeled label) ⟨labeled_injective label bij a,labeled_surjective label bij a⟩

variable (fiberCard : ∀ (a : I) (h : T.History a), #(T.Fiber h) = #K)

private noncomputable def choiceLabel {a : I} (t : T.Node a) : K :=
  (Cardinal.eq.mp (fiberCard a (T.history t))).some ⟨t,rfl⟩

private theorem choiceLabel_bijective {a : I} (h : T.History a) :
    Function.Bijective (fun t : T.Fiber h => choiceLabel fiberCard t.val) := by
  let e := (Cardinal.eq.mp (fiberCard a h)).some
  have eqn : (fun t : T.Fiber h => choiceLabel fiberCard t.val) = e := by
    funext t
    obtain ⟨t,ht⟩ := t
    subst h
    rfl
  rw [eqn]
  exact e.bijective


noncomputable abbrev code {a : I} (t : T.Node a) := T.labeled (choiceLabel fiberCard) t

theorem code_res {i j : I} (h : i ≤ j) (t : T.Node j) : T.code fiberCard (T.res h t) = cutSeq h (T.code fiberCard t) :=
  T.labeled_res _ h t

theorem code_injective [WellFoundedLT I] (a : I) : Function.Injective (T.code fiberCard (a := a)) :=
  T.labeled_injective _ (fun _ => choiceLabel_bijective fiberCard) a

theorem code_surjective [WellFoundedLT I] (a : I) : Function.Surjective (T.code fiberCard (a := a)) :=
  T.labeled_surjective _ (fun _ => choiceLabel_bijective fiberCard) a

noncomputable abbrev codeEquiv [WellFoundedLT I] (a : I) : T.Node a ≃ (Iic a → K) :=
  T.labeledEquiv (choiceLabel fiberCard) (fun _ => choiceLabel_bijective fiberCard) a

end Tree
end Collapse
