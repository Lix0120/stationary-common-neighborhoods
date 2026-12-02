import StationaryPH.Collapse.Tree
import StationaryPH.Stationary

namespace Collapse

open Set Cardinal
universe u
variable {I : Type u} [LinearOrder I] {K : Type u}

/-- A node with its level, ordered by end extension. -/
structure Position (T : Tree I) where
  level : I
  node : T.Node level

instance {T : Tree I} : PartialOrder (Position T) where
  le p q := ∃ h : q.level ≤ p.level, T.res h p.node = q.node
  le_refl p := ⟨le_rfl,T.refl p.node⟩
  le_trans p q r hp hq := by
    obtain ⟨h,he⟩ := hp
    obtain ⟨h',he'⟩ := hq
    exact ⟨h'.trans h,(T.comp h' h p.node).symm.trans ((congrArg (T.res h') he).trans he')⟩
  le_antisymm p q hp hq := by
    obtain ⟨i,s⟩ := p
    obtain ⟨j,t⟩ := q
    have eqn : i = j := le_antisymm hq.choose hp.choose
    subst j
    exact congrArg (Position.mk i) ((T.refl s).symm.trans hp.choose_spec)

def sequences (I K : Type u) [LinearOrder I] : Tree I where
  Node a := Iic a → K
  res := Tree.cutSeq
  refl _ := rfl
  comp _ _ _ := rfl

abbrev Sequence (I K : Type u) [LinearOrder I] := Position (sequences I K)

noncomputable def Tree.codeIso [WellFoundedLT I] (T : Tree I)
    (fiberCard : ∀ (a : I) (h : T.History a), #(T.Fiber h) = #K) : Position T ≃o Sequence I K where
  toFun p := ⟨p.level,T.code fiberCard p.node⟩
  invFun p := ⟨p.level,(T.codeEquiv fiberCard p.level).symm p.node⟩
  left_inv p := congrArg (Position.mk p.level) ((T.codeEquiv fiberCard p.level).symm_apply_apply p.node)
  right_inv p := congrArg (Position.mk p.level) ((T.codeEquiv fiberCard p.level).apply_symm_apply p.node)
  map_rel_iff' := by
    intro p q
    constructor
    · rintro ⟨h,he⟩
      exact ⟨h,T.code_injective fiberCard q.level ((T.code_res fiberCard h p.node).trans he)⟩
    · rintro ⟨h,he⟩
      exact ⟨h,(T.code_res fiberCard h p.node).symm.trans (congrArg (T.code fiberCard) he)⟩

/-- The collapse consists of partial functions on μ with domain of size less than μ. -/
structure Condition (μ : Cardinal.{u}) (K : Type u) where
  dom : Set μ.ord.toType
  small : #dom < μ
  value : dom → K

instance {μ : Cardinal.{u}} : PartialOrder (Condition μ K) where
  le p q := ∃ h : q.dom ⊆ p.dom, ∀ x : q.dom, p.value ⟨x.val,h x.prop⟩ = q.value x
  le_refl p := ⟨Subset.rfl,fun _ => rfl⟩
  le_trans p q r hp hq := by
    obtain ⟨h,he⟩ := hp
    obtain ⟨h',he'⟩ := hq
    exact ⟨h'.trans h,fun x => (he ⟨x.val,h' x.prop⟩).trans (he' x)⟩
  le_antisymm p q hp hq := by
    obtain ⟨d,hd,f⟩ := p
    obtain ⟨e,he,g⟩ := q
    have eqn : d = e := Subset.antisymm hq.choose hp.choose
    subst e
    exact congrArg (Condition.mk d hd) (funext hp.choose_spec)

theorem small_Iic {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (a : μ.ord.toType) : #(Iic a) < μ := by
  letI := Cardinal.noMaxOrder hμ
  obtain ⟨b,hb⟩ := exists_gt a
  exact (mk_le_mk_of_subset (Iic_subset_Iio.mpr hb)).trans_lt (mk_Iio_ord_toType b)

/-- The end-extension tree of nonempty successor-length sequences is a dense suborder of the collapse. -/
def Sequence.toCondition {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) : Sequence μ.ord.toType K ↪o Condition μ K where
  toFun p := ⟨Iic p.level,small_Iic hμ p.level,p.node⟩
  inj' := by
    rintro ⟨i,f⟩ ⟨j,g⟩ he
    have hd : Iic i = Iic j := congrArg Condition.dom he
    have hij := Iic_injective hd
    subst j
    exact congrArg (Position.mk i) (eq_of_heq (Condition.mk.inj he).2)
  map_rel_iff' := by
    intro p q
    constructor
    · rintro ⟨h,he⟩
      exact ⟨Iic_subset_Iic.mp h,funext he⟩
    · rintro ⟨h,he⟩
      exact ⟨Iic_subset_Iic.mpr h,congrFun he⟩

theorem Sequence.dense [Nonempty K] {μ : Cardinal.{u}} (hμ : μ.IsRegular) (p : Condition μ K) :
    ∃ s : Sequence μ.ord.toType K, toCondition hμ.aleph0_le s ≤ p := by
  classical
  obtain ⟨b,hb⟩ := Extraction.exists_strict_bound hμ p.small
  let f (x : Iic b) : K := if h : x.val ∈ p.dom then p.value ⟨x.val,h⟩ else Classical.arbitrary K
  refine ⟨⟨b,f⟩,fun x hx => (hb x hx).le,fun x => ?_⟩
  exact dif_pos x.prop

end Collapse
