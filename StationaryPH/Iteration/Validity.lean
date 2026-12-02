import StationaryPH.Iteration.FiniteFormula
import StationaryPH.Iteration.MasterCodes

namespace Threading.Material
open Set FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {α : Type} {M : Set ZFSet.{u}}

def tag (a b x y : ZFSet.{u}) := ZFSet.pair (ZFSet.pair a b) (ZFSet.pair x y)
def mark (a : ZFSet.{u}) := ZFSet.pair ∅ a

private def tagF (t a b x y : α) : Fml α := exSets fun i k => exSets fun j v =>
  isPair (j k) (j (i a)) (j (i b)) ⊓ isPair v (j (i x)) (j (i y)) ⊓ isPair (j (i t)) (j k) v

private theorem realize_tagF (W : ZFCMinus M) (ρ : α → M) (t a b x y : α) :
    (tagF t a b x y).Realize ρ ↔ (ρ t).1 = tag (ρ a).1 (ρ b).1 (ρ x).1 (ρ y).1 := by
  simp only [tagF,realize_exSets,Language.Formula.realize_inf,realize_isPair W.transitive,extend,Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun ⟨_,_,⟨h₁,h₂⟩,h⟩ => h.trans (congrArg₂ ZFSet.pair h₁ h₂),
    fun h => ⟨⟨_,W.pairCode_mem (ρ a).2 (ρ b).2⟩,⟨_,W.pairCode_mem (ρ x).2 (ρ y).2⟩,⟨rfl,rfl⟩,h⟩⟩

private def atF (s a b x y : α) : Fml α := exIn s fun i t => tagF t (i a) (i b) (i x) (i y)

private theorem realize_atF (W : ZFCMinus M) (ρ : α → M) (s a b x y : α) :
    (atF s a b x y).Realize ρ ↔ tag (ρ a).1 (ρ b).1 (ρ x).1 (ρ y).1 ∈ (ρ s).1 := by
  simp only [atF,realize_exIn W.transitive,realize_tagF W,extend,Sum.elim_inl,Sum.elim_inr,exists_prop]
  exact ⟨fun ⟨_,h,rfl⟩ => h,fun h => ⟨_,h,rfl⟩⟩

private def sumF (sub x y z : α) : Fml α := exSets fun i k =>
  isPair k (i z) (i x) ⊓ hasEdge (i sub) k (i y)

private theorem realize_sumF (W : ZFCMinus M) (ρ : α → M) (sub x y z : α) :
    (sumF sub x y z).Realize ρ ↔ ZFSet.pair (ZFSet.pair (ρ z).1 (ρ x).1) (ρ y).1 ∈ (ρ sub).1 := by
  simp only [sumF,realize_exSets,Language.Formula.realize_inf,realize_isPair W.transitive,realize_hasEdge W.transitive,extend,Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun ⟨k,h,hk⟩ => h ▸ hk,fun h => ⟨⟨_,W.pairCode_mem (ρ z).2 (ρ x).2⟩,rfl,h⟩⟩

private def atHeight (b h : α) := isMem b h ⊔ isEq b h
abbrev AtHeight (b h : ZFSet.{u}) := b ∈ h ∨ b = h

private def shapeF (s o h d empty : α) : Fml α := allIn s fun i t =>
  (exIn (i h) fun j a => isPair (j t) (j (i empty)) a) ⊔
  exIn (i o) fun j b => atHeight b (j (i h)) ⊓ exIn b fun k a => exIn a fun l x =>
    exIn (l (k (j (i d)))) fun m y => tagF (m (l (k (j t)))) (m (l a)) (m (l (k b))) (m x) y

def Shape (s o h d : ZFSet.{u}) := ∀ t ∈ s, (∃ a ∈ h, t = mark a) ∨
  ∃ b ∈ o, AtHeight b h ∧ ∃ a ∈ b, ∃ x ∈ a, ∃ y ∈ d, t = tag a b x y

private theorem realize_shapeF (W : ZFCMinus M) (ρ : α → M) (s o h d empty : α) (he : (ρ empty).1 = ∅) :
    (shapeF s o h d empty).Realize ρ ↔ Shape (ρ s).1 (ρ o).1 (ρ h).1 (ρ d).1 := by
  simp only [Shape,shapeF,atHeight,AtHeight,realize_allIn W.transitive,realize_exIn W.transitive,
    Language.Formula.realize_sup,Language.Formula.realize_inf,realize_isMem,realize_isEq,realize_isPair W.transitive,
    realize_tagF W,extend,Sum.elim_inl,Sum.elim_inr,he,mark,exists_prop]

private def totalF (s o h d : α) : Fml α := allIn o fun i b => (atHeight b (i h)).imp
  (allIn b fun j a => allIn a fun k x => exIn (k (j (i d))) fun l y =>
    atF (l (k (j (i s)))) (l (k a)) (l (k (j b))) (l x) y ⊓
    allIn (l (k (j (i d)))) fun m z =>
      (atF (m (l (k (j (i s))))) (m (l (k a))) (m (l (k (j b)))) (m (l x)) z).imp (isEq z (m y)))

def Total (s o h d : ZFSet.{u}) := ∀ b ∈ o, AtHeight b h → ∀ a ∈ b, ∀ x ∈ a,
  ∃ y ∈ d, tag a b x y ∈ s ∧ ∀ z ∈ d, tag a b x z ∈ s → z = y

private theorem realize_totalF (W : ZFCMinus M) (ρ : α → M) (s o h d : α) :
    (totalF s o h d).Realize ρ ↔ Total (ρ s).1 (ρ o).1 (ρ h).1 (ρ d).1 := by
  simp only [Total,totalF,atHeight,AtHeight,realize_allIn W.transitive,realize_exIn W.transitive,
    Language.Formula.realize_sup,Language.Formula.realize_inf,Language.Formula.realize_imp,realize_isMem,realize_isEq,realize_atF W,
    extend,Sum.elim_inl,Sum.elim_inr,exists_prop]

private def equationF (s a b c x d sub : α) : Fml α := allIn d fun i y => allIn (i d) fun j z => allIn (j (i d)) fun k t =>
  (atF (k (j (i s))) (k (j (i a))) (k (j (i b))) (k (j (i x))) (k (j y)) ⊓
   atF (k (j (i s))) (k (j (i b))) (k (j (i c))) (k (j (i x))) (k z) ⊓
   atF (k (j (i s))) (k (j (i a))) (k (j (i c))) (k (j (i x))) t).imp (sumF (k (j (i sub))) (k (j y)) (k z) t)

def Equation (s a b c x d sub : ZFSet.{u}) := ∀ y ∈ d, ∀ z ∈ d, ∀ t ∈ d,
  (tag a b x y ∈ s ∧ tag b c x z ∈ s) ∧ tag a c x t ∈ s → ZFSet.pair (ZFSet.pair t y) z ∈ sub

private theorem realize_equationF (W : ZFCMinus M) (ρ : α → M) (s a b c x d sub : α) :
    (equationF s a b c x d sub).Realize ρ ↔ Equation (ρ s).1 (ρ a).1 (ρ b).1 (ρ c).1 (ρ x).1 (ρ d).1 (ρ sub).1 := by
  simp only [Equation,equationF,realize_allIn W.transitive,Language.Formula.realize_inf,Language.Formula.realize_imp,
    realize_atF W,realize_sumF W,extend,Sum.elim_inl,Sum.elim_inr]

private def coherentF (s o h d sub ω : α) : Fml α := allIn o fun i c => (atHeight c (i h)).imp (allIn c fun j b =>
  allIn b fun k a => exSets fun l u => finiteSetF (l (k (j (i ω)))) u ⊓ allIn (l a) fun m x =>
    (isMem x (m u)).not.imp (equationF (m (l (k (j (i s))))) (m (l a)) (m (l (k b))) (m (l (k (j c)))) x
      (m (l (k (j (i d))))) (m (l (k (j (i sub)))))))

def Coherent (s o h d sub : ZFSet.{u}) := ∀ c ∈ o, AtHeight c h → ∀ b ∈ c, ∀ a ∈ b,
  {x | x ∈ a ∧ ¬ Equation s a b c x d sub}.Finite

theorem finiteCode_mem (W : ZFCMinus M) {S : Set ZFSet.{u}} (hs : S.Finite) (hin : S ⊆ M) :
    ∃ u : M, u.1.toSet = S := by
  letI : Fintype S := hs.fintype
  let e := (Fintype.equivFin S).symm
  let d := ZFSet.range (fun i => (e i).1)
  have hd : d ∈ M := W.finiteRange_mem (fun i => (e i).1) (fun i => hin (e i).2)
  refine ⟨⟨d,hd⟩,Set.ext fun z => ?_⟩
  change z ∈ ZFSet.range _ ↔ _
  rw [ZFSet.mem_range]
  exact ⟨fun ⟨i,he⟩ => he ▸ (e i).2,fun hz => ⟨e.symm ⟨z,hz⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩⟩

private theorem realize_coherentF (W : ZFCMinus M) (ρ : α → M) (s o h d sub ω : α) (hω : (ρ ω).1 = ZFSet.omega) :
    (coherentF s o h d sub ω).Realize ρ ↔ Coherent (ρ s).1 (ρ o).1 (ρ h).1 (ρ d).1 (ρ sub).1 := by
  simp only [coherentF,atHeight,realize_allIn W.transitive,Language.Formula.realize_sup,Language.Formula.realize_imp,
    realize_isMem,realize_isEq,realize_exSets,Language.Formula.realize_inf,Language.Formula.realize_not,realize_equationF W,
    extend,Sum.elim_inl,Sum.elim_inr]
  apply forall_congr'; intro c; apply forall_congr'; intro hc; apply forall_congr'; intro hh
  apply forall_congr'; intro b; apply forall_congr'; intro hb; apply forall_congr'; intro a; apply forall_congr'; intro ha
  let bad := {x | x ∈ a ∧ ¬ Equation (ρ s).1 a b c x (ρ d).1 (ρ sub).1}
  have small (t : M) := realize_finiteSetF W (extend (extend (extend (extend ρ ⟨c,W.transitive (ρ o).2 hc⟩)
    ⟨b,W.transitive (W.transitive (ρ o).2 hc) hb⟩) ⟨a,W.transitive (W.transitive (W.transitive (ρ o).2 hc) hb) ha⟩) t)
    (.inl (.inl (.inl (.inl ω)))) (.inr ()) hω
  constructor
  · rintro ⟨t,ht,h⟩
    exact ((small t).1 ht).subset (fun x hx => by by_contra hn; exact hx.2 (h x hx.1 hn))
  · intro H
    obtain ⟨t,ht⟩ := finiteCode_mem W (S := bad) H (fun x hx => W.transitive (W.transitive (W.transitive (W.transitive (ρ o).2 hc) hb) ha) hx.1)
    refine ⟨t,(small t).2 (ht ▸ H),fun x hx h => ?_⟩
    by_contra he
    exact h (show x ∈ t.1.toSet from ht.symm ▸ (show x ∈ bad from ⟨hx,he⟩))

/-- The membership formula for the two-coherent conditions, with the ordinal,
the group, its subtraction graph, the empty set and ω as parameters. -/
def conditionF (s o d sub empty ω : α) : Fml α := exIn o fun i h =>
  shapeF (i s) (i o) h (i d) (i empty) ⊓ (allIn h fun j a => hasEdge (j (i s)) (j (i empty)) a) ⊓
  totalF (i s) (i o) h (i d) ⊓ coherentF (i s) (i o) h (i d) (i sub) (i ω)

def Condition (s o d sub : ZFSet.{u}) := ∃ h ∈ o,
  ((Shape s o h d ∧ ∀ a ∈ h, mark a ∈ s) ∧ Total s o h d) ∧ Coherent s o h d sub

theorem realize_conditionF (W : ZFCMinus M) (ρ : α → M) (s o d sub empty ω : α)
    (h0 : (ρ empty).1 = ∅) (hω : (ρ ω).1 = ZFSet.omega) :
    (conditionF s o d sub empty ω).Realize ρ ↔ Condition (ρ s).1 (ρ o).1 (ρ d).1 (ρ sub).1 := by
  rw [conditionF,realize_exIn W.transitive,Condition]
  apply exists_congr; intro h; rw [← exists_prop]; apply exists_congr; intro hh
  let ρ' := extend ρ ⟨h,W.transitive (ρ o).2 hh⟩
  have shape := realize_shapeF W ρ' (.inl s) (.inl o) (.inr ()) (.inl d) (.inl empty) h0
  have co := realize_coherentF W ρ' (.inl s) (.inl o) (.inr ()) (.inl d) (.inl sub) (.inl ω) hω
  simp only [Language.Formula.realize_inf,realize_allIn W.transitive,realize_hasEdge W.transitive,
    realize_totalF W,show ρ' = _ from rfl] at shape co ⊢
  exact and_congr (and_congr (and_congr shape (by simp only [extend,Sum.elim_inl,Sum.elim_inr,h0,mark])) Iff.rfl) co

end
end Threading.Material
