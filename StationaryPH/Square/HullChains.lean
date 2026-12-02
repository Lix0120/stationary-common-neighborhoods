import StationaryPH.Square.HullMaps

namespace Square.Jensen.Hull
open Set FirstOrder Forcing Forcing.SetFormula
open Constructible (ordinal)
universe u
noncomputable section

theorem Elementary.mem_pair_parts {β : Ordinal.{u}} {S : Set ZFSet.{u}} (el : Elementary β S)
    {a b : ZFSet.{u}} (ha : a ∈ level β) (hb : b ∈ level β) (hx : ZFSet.pair a b ∈ S) : a ∈ S ∧ b ∈ S := by
  let w : (level β).toSet := ⟨_,el.subset hx⟩
  let χ : Fml (Unit ⊕ Unit) := exSets fun l z => isPair (l (Sum.inl ())) (l (Sum.inr ())) z
  let χ' : Fml (Unit ⊕ Unit) := exSets fun l z => isPair (l (Sum.inl ())) z (l (Sum.inr ()))
  let p : Unit → (level β).toSet := fun _ => w
  have h {y} : χ.Realize (extend p y) ↔ ∃ z : (level β).toSet, ZFSet.pair a b = ZFSet.pair y.1 z.1 := by
    simp only [χ,realize_exSets,realize_isPair (transitive_level _)]; rfl
  have h' {z} : χ'.Realize (extend p z) ↔ ∃ y : (level β).toSet, ZFSet.pair a b = ZFSet.pair y.1 z.1 := by
    simp only [χ',realize_exSets,realize_isPair (transitive_level _)]; rfl
  exact ⟨el.definablyClosed χ p (fun _ => hx) ⟨a,ha⟩ (h.2 ⟨⟨b,hb⟩,rfl⟩)
    (fun _ hy => Subtype.ext (ZFSet.pair_inj.1 (h.1 hy).choose_spec).1.symm),
    el.definablyClosed χ' p (fun _ => hx) ⟨b,hb⟩ (h'.2 ⟨⟨a,ha⟩,rfl⟩)
    (fun _ hz => Subtype.ext (ZFSet.pair_inj.1 (h'.1 hz).choose_spec).2.symm)⟩

def cut (α : Ordinal.{u}) (X : Set ZFSet.{u}) : Ordinal.{u} :=
  ⨆ i : {i : Iio α // ordinal i.1 ∈ X}, Order.succ i.1.1

theorem cut_le (α : Ordinal.{u}) (X : Set ZFSet.{u}) : cut α X ≤ α :=
  Ordinal.iSup_le (fun i => Order.succ_le_iff.2 i.1.2)

theorem lt_cut {α : Ordinal.{u}} {X : Set ZFSet.{u}} {δ : Ordinal.{u}} (lt : δ < α) (h : ordinal δ ∈ X) :
    δ < cut α X := (Order.lt_succ _).trans_le (Ordinal.le_iSup (fun i : {i : Iio α // ordinal i.1 ∈ X} =>
      Order.succ i.1.1) ⟨⟨δ,lt⟩,h⟩)

theorem mem_cut {α : Ordinal.{u}} {X : Set ZFSet.{u}} (hi : Initial α X) {δ : Ordinal.{u}} (lt : δ < α) :
    ordinal δ ∈ X ↔ δ < cut α X := by
  refine ⟨lt_cut lt,fun h => ?_⟩
  obtain ⟨i,hi'⟩ := Ordinal.lt_iSup_iff.1 h
  exact (lt_or_eq_of_le (Order.lt_succ_iff.1 hi')).elim (hi i.1.1 i.1.2 i.2 δ)
    (fun e => e.symm ▸ i.2)

theorem cut_mono {α : Ordinal.{u}} {X Y : Set ZFSet.{u}} (h : X ⊆ Y) : cut α X ≤ cut α Y :=
  Ordinal.iSup_le (fun i => Order.succ_le_iff.2 (lt_cut i.1.2 (h i.2)))

theorem hull_mono {β α : Ordinal.{u}} {T U : Set ZFSet.{u}} (hu : U ⊆ (level β).toSet)
    (h : T ⊆ U) : hull β α T ⊆ hull β α U :=
  hull_least (hull_elementary _ _ _) (h.trans (subset_hull _ hu)) (hull_initial _ _ _)

/-- Clause (iv) of Jensen's definition of Q. -/
def BoundedHulls (β α : Ordinal.{u}) : Prop :=
  ∀ p ∈ level β, ∃ X, Elementary β X ∧ p ∈ X ∧ Initial α X ∧ cut α X < α

theorem BoundedHulls.finite {β α : Ordinal.{u}} (h : BoundedHulls β α) {T : Finset ZFSet.{u}}
    (hT : (T : Set _) ⊆ (level β).toSet) (hβ : 0 < β) : cut α (hull β α (T : Set _)) < α := by
  classical
  have encode (F : Finset ZFSet.{u}) (hF : (F : Set _) ⊆ (level β).toSet) :
      ∃ p ∈ level β, ∀ X, Elementary β X → p ∈ X → (F : Set _) ⊆ X := by
    revert hF
    refine Finset.induction_on F ?_ ?_
    · intro _; exact ⟨ordinal 0,ordinal_mem_of_lt hβ,fun _ _ _ _ h => (Finset.not_mem_empty _ h).elim⟩
    · intro a F _ ih hF
      have ha : a ∈ level β := hF (Finset.mem_insert_self _ _)
      obtain ⟨p,hp,h⟩ := ih (fun x hx => hF (Finset.mem_insert_of_mem hx))
      refine ⟨ZFSet.pair a p,Closed.pairCode (level_closed β) ha hp,fun X el hm x hx => ?_⟩
      obtain ⟨aX,pX⟩ := el.mem_pair_parts ha hp hm
      exact (Finset.mem_insert.1 hx).elim (fun e => e.symm ▸ aX) (fun hi => h X el pX hi)
  obtain ⟨p,hp,e⟩ := encode T hT
  obtain ⟨X,el,hx,hi,lt⟩ := h p hp
  exact (cut_mono (hull_least el (e X el hx) hi)).trans_lt lt

end
end Square.Jensen.Hull
