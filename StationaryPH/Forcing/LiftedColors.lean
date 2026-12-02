import StationaryPH.Forcing.BooleanExtraction
import StationaryPH.Forcing.ShortUnions
import StationaryPH.Descent.BooleanNames

namespace Forcing
open Set Cardinal FirstOrder Extraction Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {κ Λ : Cardinal.{u}}

theorem hereditarySize_subset_ord (hu : ℵ₀ ≤ κ) (S : Set κ.ord.toType) :
    HasHereditarySizeLE κ (subsetCode (vertex κ) S) := by
  let f : Option κ.ord.toType → ZFSet.{u} := Option.elim' (subsetCode (vertex κ) S) (vertex κ)
  refine ⟨ZFSet.range f,?_,ZFSet.mem_range.2 ⟨none,rfl⟩,(card_range_le _).trans_eq (by rw [mk_option,mk_ord_toType,add_one_eq hu])⟩
  intro x hx y hy
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hx
  cases i with
  | none => obtain ⟨i,_,rfl⟩ := mem_subsetCode.1 hy; exact ZFSet.mem_range.2 ⟨some i,rfl⟩
  | some i => obtain ⟨j,_,rfl⟩ := mem_ordinalValue_iff.1 hy; exact ZFSet.mem_range.2 ⟨some j,rfl⟩

theorem stationary_of_elementary_hereditary {W : Set ZFSet.{u}} (hW : Transitive W)
    (hu : ℵ₀ ≤ κ) (j : W ↪ₑ[setLanguage] {x | HasHereditarySizeLE κ x}) (incl : ∀ a, (j a).1 = a.1)
    (hk : kappaSet κ ∈ W) {S : Set κ.ord.toType} (hS : subsetCode (vertex κ) S ∈ W)
    (hs : StationaryOver W S) : Stationary S := by
  let H := {x | HasHereditarySizeLE κ x}
  have hH : Transitive H := by
    rintro x a ⟨T,hT,ha,hsize⟩ hx
    exact ⟨T,hT,hT.subset_of_mem ha hx,hsize⟩
  have h := (stationaryOver_iff hW hH j hS hk (incl _) (incl _)).1 hs
  exact fun C hC => h C (hereditarySize_subset_ord hu C) hC

/-- The set of color-i neighbors of x in the transitive model. -/
def internalColorRow {W : Set ZFSet.{u}} (W₀ : ZFCMinus W) (hk : kappaSet κ ∈ W) (hΛ : Λ < κ)
    (c : PairColoring κ.ord.toType Λ.ord.toType) (hc : Coding.coloringGraphWith (vertex κ) (vertex Λ) c ∈ W)
    (x : κ.ord.toType) (i : Λ.ord.toType) : subsets W₀.separationReplacement hk := by
  have vertex_mem (y : κ.ord.toType) := W₀.transitive hk (mem_subsetCode.2 ⟨y,trivial,rfl⟩)
  let e := Ordinal.principalSegToType (Cardinal.ord_lt_ord.2 hΛ)
  have hi : vertex Λ i ∈ W := by
    rw [show vertex Λ i = vertex κ (e i) from (ordinalValue_principal e i).symm]
    exact vertex_mem _
  have h := W₀.separationReplacement.sep_mem (show ZFSet.range (vertex κ) ∈ W from (range_eq_subsetCode _).symm ▸ hk)
    (Term.pair (Term.upair (.param (vertex_mem x)) (.input : Term W (vertex κ) _)) (.param hi)) (.param hc)
  exact ⟨neighbors c i x,by simpa only [Coding.edge_iff ordinalValue_injective ordinalValue_injective] using h⟩

namespace BooleanLift
variable {M N : Set ZFSet.{u}} {P Q R : Type u}
    [PartialOrder P] [OrderTop P] [PartialOrder Q] [OrderTop Q] [PartialOrder R] [OrderTop R]
    (A : BooleanLift κ M N P Q R)

abbrev colorRow := @internalColorRow κ Λ A.W A.modelW A.kappaW

variable (hΛ : Λ < κ) (c : PairColoring κ.ord.toType Λ.ord.toType)
    (hc : Coding.coloringGraphWith (vertex κ) (vertex Λ) c ∈ A.W)

abbrev colorValue (x : κ.ord.toType) (i : Λ.ord.toType) := A.seedValue (A.colorRow hΛ c hc x i)

theorem sup_colorValue (hκ : ℵ₀ ≤ κ) (hW : ClosedSequences A.W (Order.succ Λ)) (x : κ.ord.toType) :
    ⨆ i, A.colorValue hΛ c hc x i = ⊤ := by
  let f := A.colorRow hΛ c hc x
  obtain ⟨a,ha,hv⟩ := A.union_value (Order.succ_le_of_lt hΛ) hW
    (show #Λ.ord.toType < Order.succ Λ by rw [mk_ord_toType]; exact Order.lt_succ _) f
  have hm : ∀ y, y ∈ a.1 ↔ y ≠ x := by
    intro y; rw [ha,mem_iUnion]
    constructor
    · rintro ⟨i,hy⟩; exact (show y ∈ neighbors c i x from hy).1.symm
    · intro hy; exact ⟨c ⟨s(x,y),fun h => hy (Sym2.mk_isDiag_iff.1 h).symm⟩,hy.symm,rfl⟩
  letI := Cardinal.noMaxOrder hκ
  obtain ⟨d,hd⟩ := exists_gt x
  have hn := A.bounded_null aᶜ d (fun y hy => by
    have hxy : y = x := not_ne_iff.1 (fun h => hy ((hm y).2 h))
    exact hxy ▸ hd)
  have hb : (A.seedValue a)ᶜ = ⊥ := (A.value_compl _).symm.trans hn
  exact hv.symm.trans (compl_eq_bot.1 hb)

theorem disjoint_colorValues (x : κ.ord.toType) (i j : Λ.ord.toType) (hij : i ≠ j) :
    A.colorValue hΛ c hc x i ⊓ A.colorValue hΛ c hc x j = ⊥ := by
  let f := A.colorRow hΛ c hc x
  have he : f i ⊓ f j = ⊥ := by
    apply Subtype.ext; apply Set.eq_empty_iff_forall_not_mem.2
    intro y ⟨hi,hj⟩
    exact hij (hi.2.symm.trans hj.2)
  exact (A.value_inf _ _).symm.trans ((congrArg A.seedValue he).trans (map_bot A.seedHom))

theorem stationary_restriction (hW : ClosedSequences A.W (Order.succ Λ))
    (hne : Nonempty κ.ord.toType) (p : Q) (t : Set (κ.ord.toType × Λ.ord.toType))
    (ht : #t ≤ Λ) (h : Name.ForcesSubset (check (subsetCode Descent.entry t)) (Descent.nameOfValues (A.colorValue hΛ c hc)) p) :
    StationaryOver A.W (Descent.constraints c t) ∧ subsetCode (vertex κ) (Descent.constraints c t) ∈ A.W := by
  let f (a : t) := A.colorRow hΛ c hc a.val.1 a.val.2
  obtain ⟨a,ha,hv⟩ := A.inter_value (Order.succ_le_of_lt hΛ) hW (Order.lt_succ_iff.2 ht) f
  have e : a.1 = Descent.constraints c t := by
    rw [ha]; ext y; rw [mem_iInter]
    exact ⟨fun h z hz => h ⟨z,hz⟩,fun h z => h z z.2⟩
  have ha' : a ∉ A.ideal := fun hnull => Descent.positive_of_forced_restriction _ p t h
    (hv.symm.trans hnull)
  exact ⟨e ▸ A.positive_stationaryOver hne a ha',e ▸ a.2⟩

include hΛ hc in
/-- The name for the lifted coloring in Lemma 3.5 and the conclusion of Lemma 2.5. -/
theorem stationaryPattern_of_stationary (hκ : κ.IsRegular) (hlam : ℵ₀ ≤ Λ) (hW : ClosedSequences A.W (Order.succ Λ))
    (hS : ∀ S, subsetCode (vertex κ) S ∈ A.W → StationaryOver A.W S → Stationary S)
    (hpow : ∀ θ, ℵ₀ ≤ θ → θ < κ → θ ^< Λ < κ) (hQ : ClosedBelow (Order.succ Λ) (univ : Set Q)) :
    ∃ (B : Set κ.ord.toType) (i : Λ.ord.toType), StationaryPattern c i B := by
  let b := A.colorValue hΛ c hc
  have hu := hlam.trans hΛ.le
  have hne := Ordinal.toType_nonempty_iff_ne_zero.2 (mt Cardinal.ord_eq_zero.1 (aleph0_pos.trans_le hu).ne')
  apply Descent.stationaryPattern_of_name hκ hlam hΛ hpow hQ c (Descent.nameOfValues b)
    (Descent.totalOn_nameOfValues b (A.sup_colorValue hΛ c hc hu hW))
  intro p t ht H
  obtain ⟨hs,hc'⟩ := A.stationary_restriction hΛ c hc hW hne p t ht H
  exact hS _ hc' hs

include hΛ hc in
/-- The name for the lifted coloring in Lemma 3.5 and the conclusion of Lemma 2.5. -/
theorem stationaryPattern (hκ : κ.IsRegular) (hlam : ℵ₀ ≤ Λ) (hW : ClosedSequences A.W (Order.succ Λ))
    (j : A.W ↪ₑ[setLanguage] {x | HasHereditarySizeLE κ x}) (incl : ∀ a, (j a).1 = a.1)
    (hpow : ∀ θ, ℵ₀ ≤ θ → θ < κ → θ ^< Λ < κ) (hQ : ClosedBelow (Order.succ Λ) (univ : Set Q)) :
    ∃ (B : Set κ.ord.toType) (i : Λ.ord.toType), StationaryPattern c i B :=
  A.stationaryPattern_of_stationary hΛ c hc hκ hlam hW
    (fun _ h => stationary_of_elementary_hereditary A.modelW.transitive (hlam.trans hΛ.le) j incl A.kappaW h) hpow hQ

end BooleanLift
end
end Forcing
