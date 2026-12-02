import StationaryPH.Forcing.ModelOperations
import StationaryPH.Forcing.ExtensionAxioms

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {W : Set ZFSet.{u}}

private theorem rangeEquiv {I : Type u} (v : I → ZFSet.{u}) (hv : Function.Injective v) :
    ∃ e : I ≃ (ZFSet.range v).toSet, ∀ i, (e i).1 = v i := by
  let f (i : I) : (ZFSet.range v).toSet := ⟨v i,ZFSet.mem_range.2 ⟨i,rfl⟩⟩
  refine ⟨Equiv.ofBijective f ⟨fun _ _ h => hv (congrArg Subtype.val h),?_⟩,fun _ => rfl⟩
  rintro ⟨x,hx⟩
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hx
  exact ⟨i,rfl⟩

private theorem enumerate (W₀ : ZFMinus W) {I : Type u} [LinearOrder I] [WellFoundedLT I]
    (v : I → ZFSet.{u}) (hv : Function.Injective v) (hd : ZFSet.range v ∈ W) (R : W)
    (hr : ∀ a b, ZFSet.pair (v a) (v b) ∈ R.1 ↔ a < b) :
    ∃ o : W, o.1 = ZFSet.range (ordinalValue (K := I)) ∧ o.1.IsOrdinal ∧ ∃ e : o.1.toSet ≃ (ZFSet.range v).toSet,
      graph (fun x : o.1.toSet => x.1) (fun x => (e x).1) ∈ W := by
  let f := ordinalValue (K := I)
  have H := W₀.collapse_graph_mem v hd wellFounded_lt R hr
  have he : collapse (· < ·) wellFounded_lt = f := by
    funext i
    apply collapse_eq
    · exact fun _ _ => ordinalValue_mem.symm
    · intro a z hz; obtain ⟨b,_,hb⟩ := mem_ordinalValue_iff.1 hz; exact ⟨b,hb⟩
  rw [he] at H
  let o := ZFSet.range f
  have ho : o ∈ W := by simpa only [graphRange_graph] using W₀.graphRange_mem H
  obtain ⟨d,hd'⟩ := rangeEquiv f ordinalValue_injective
  obtain ⟨t,ht⟩ := rangeEquiv v hv
  let e := d.symm.trans t
  refine ⟨⟨o,ho⟩,rfl,(by simpa only [o,f,range_eq_subsetCode] using (carrier_isOrdinal (K := I))),e,?_⟩
  let φ : Fml (Unit ⊕ Fin 3) := exIn (Sum.inr 0) fun i a => exIn (i (Sum.inr 1)) fun j b =>
    isPair (j (i (Sum.inl ()))) (j a) b ⊓ hasEdge (j (i (Sum.inr 2))) b (j a)
  let g := graph (fun x : o.toSet => x.1) (fun x => (e x).1)
  have memg (z : ZFSet) : z ∈ g ↔ ∃ a ∈ o, ∃ b ∈ ZFSet.range v, z = ZFSet.pair a b ∧ ZFSet.pair b a ∈ graph v f := by
    change z ∈ ZFSet.range _ ↔ _
    rw [ZFSet.mem_range]
    constructor
    · rintro ⟨ξ,rfl⟩
      refine ⟨ξ.1,ξ.2,(e ξ).1,(e ξ).2,rfl,pair_mem_graph.2 ⟨d.symm ξ,(ht _).symm,?_⟩⟩
      rw [← hd',d.apply_symm_apply]
    · rintro ⟨a,_,b,_,rfl,h⟩
      obtain ⟨i,rfl,rfl⟩ := pair_mem_graph.1 h
      exact ⟨d i,congrArg₂ ZFSet.pair (hd' i) (by simp [e,ht])⟩
  have hs := W₀.toSeparation.sep_mem W₀.transitive φ ![⟨o,ho⟩,⟨_,hd⟩,⟨_,H⟩] (W₀.prod_mem ho hd)
    (fun z => z ∈ g) (by intro z _; change _ ↔ z.1 ∈ g; rw [memg]; simp only [φ,realize_exIn W₀.transitive,
      Language.Formula.realize_inf,realize_isPair W₀.transitive,realize_hasEdge W₀.transitive,extend,Sum.elim_inr,Sum.elim_inl,exists_prop]; rfl)
  have eqn : (ZFSet.prod o (ZFSet.range v)).sep (fun z => z ∈ g) = g := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_sep]
    refine ⟨And.right,fun hz => ⟨?_,hz⟩⟩
    obtain ⟨a,ha,b,hb,rfl,_⟩ := (memg z).1 hz
    exact ZFSet.pair_mem_prod.2 ⟨ha,hb⟩
  change g ∈ W
  exact eqn ▸ hs

private def leastIndex {α : Type} (g x i : α) : Fml α :=
  hasEdge g i x ⊓ allIn i fun j k => (hasEdge (j g) k (j x)).not

private theorem realize_leastIndex {α : Type} (W₀ : ZFMinus W) (ρ : α → W) (g x i : α) :
    (leastIndex g x i).Realize ρ ↔ ZFSet.pair (ρ i).1 (ρ x).1 ∈ (ρ g).1 ∧
      ∀ k ∈ (ρ i).1, ZFSet.pair k (ρ x).1 ∉ (ρ g).1 := by
  simp only [leastIndex,Language.Formula.realize_inf,realize_hasEdge W₀.transitive,realize_allIn W₀.transitive,
    Language.Formula.realize_not,extend,Sum.elim_inl,Sum.elim_inr]

/-- A partial function on an ordinal whose image covers A gives an ordinal enumeration of A in ZF⁻. -/
theorem ZFMinus.bounded_wellOrder_of_cover (W₀ : ZFMinus W) (A o g : W) (ho : o.1.IsOrdinal)
    (hfun : ∀ i x y, ZFSet.pair i x ∈ g.1 → ZFSet.pair i y ∈ g.1 → x = y)
    (hcov : ∀ x ∈ A.1, ∃ i ∈ o.1, ZFSet.pair i x ∈ g.1) :
    ∃ b : W, b.1 ⊆ o.1 ∧ b.1.IsOrdinal ∧ ∃ e : b.1.toSet ≃ A.1.toSet,
      graph (fun x : b.1.toSet => x.1) (fun x => (e x).1) ∈ W := by
  classical
  let I := Shrink.{u} A.1.toSet
  let v := groundElement A.1
  have hv : Function.Injective v := Subtype.val_injective.comp (equivShrink _).symm.injective
  have hA : ZFSet.range v = A.1 := range_groundElement A.1
  let S (i : I) := {k : ZFSet | k ∈ o.1 ∧ ZFSet.pair k (v i) ∈ g.1}
  have hs (i) : (S i).Nonempty := hcov _ ((equivShrink A.1.toSet).symm i).2
  let d (i : I) := ZFSet.mem_wf.min (S i) (hs i)
  have hd (i) := ZFSet.mem_wf.min_mem (S i) (hs i)
  have uniqueIdx (i : I) (z : ZFSet) (hz : z ∈ o.1) :
      (ZFSet.pair z (v i) ∈ g.1 ∧ ∀ k ∈ z, ZFSet.pair k (v i) ∉ g.1) ↔ z = d i := by
    constructor
    · rintro ⟨ht,hmin⟩
      rcases (ho.mem hz).mem_trichotomous (ho.mem (hd i).1) with h|h|h
      · exact (ZFSet.mem_wf.not_lt_min (S i) (hs i) ⟨hz,ht⟩ h).elim
      · exact h
      · exact (hmin _ h (hd i).2).elim
    · rintro rfl
      exact ⟨(hd i).2,fun k hk he => ZFSet.mem_wf.not_lt_min (S i) (hs i) ⟨ho.mem_trans hk (hd i).1,he⟩ hk⟩
  have rank_lt (i j : I) : (d i).rank < (d j).rank ↔ d i ∈ d j := by
    refine ⟨fun h => ?_,ZFSet.rank_lt_of_mem⟩
    rcases (ho.mem (hd i).1).mem_trichotomous (ho.mem (hd j).1) with he|he|he
    · exact he
    · exact ((congrArg ZFSet.rank he).not_lt h).elim
    · exact (h.asymm (ZFSet.rank_lt_of_mem he)).elim
  let rank (i : I) := (d i).rank
  have hinj : Function.Injective rank := by
    intro i j h
    rcases (ho.mem (hd i).1).mem_trichotomous (ho.mem (hd j).1) with H|H|H
    · exact (h.not_lt ((rank_lt i j).2 H)).elim
    · exact hv (hfun _ _ _ (hd i).2 (H.symm ▸ (hd j).2))
    · exact (h.symm.not_lt ((rank_lt j i).2 H)).elim
  letI : LinearOrder I := LinearOrder.lift' rank hinj
  letI : WellFoundedLT I := ⟨InvImage.wf rank Ordinal.lt_wf⟩
  let T := {z : I × I | z.1 < z.2}
  let R := subsetCode (prodCode v v) T
  let φ : Fml (Unit ⊕ Fin 3) := exIn (Sum.inr 0) fun i x => exIn (i (Sum.inr 0)) fun j y =>
    isPair (j (i (Sum.inl ()))) (j x) y ⊓ exIn (j (i (Sum.inr 1))) fun k a =>
      exIn (k (j (i (Sum.inr 1)))) fun l b => leastIndex (l (k (j (i (Sum.inr 2))))) (l (k (j x))) (l a) ⊓
        (leastIndex (l (k (j (i (Sum.inr 2))))) (l (k y)) b ⊓ isMem (l a) b)
  have HR := W₀.toSeparation.sep_mem W₀.transitive φ ![A,o,g] (W₀.prod_mem A.2 A.2)
    (fun z => z ∈ R) (by
      intro z _
      simp only [φ,realize_exIn W₀.transitive,Language.Formula.realize_inf,realize_isPair W₀.transitive,
        realize_leastIndex W₀,realize_isMem,extend,Sum.elim_inl,Sum.elim_inr,exists_prop]
      change (∃ x ∈ A.1, ∃ y ∈ A.1, z.1 = ZFSet.pair x y ∧ ∃ a ∈ o.1, ∃ b ∈ o.1,
        (ZFSet.pair a x ∈ g.1 ∧ ∀ k ∈ a, ZFSet.pair k x ∉ g.1) ∧
        (ZFSet.pair b y ∈ g.1 ∧ ∀ k ∈ b, ZFSet.pair k y ∉ g.1) ∧ a ∈ b) ↔ _
      constructor
      · rintro ⟨x,hx,y,hy,he,a,ha,b,hb,h₁,h₂,hab⟩
        obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 (hA.symm ▸ hx)
        obtain ⟨j,rfl⟩ := ZFSet.mem_range.1 (hA.symm ▸ hy)
        obtain rfl := (uniqueIdx i a ha).1 h₁
        obtain rfl := (uniqueIdx j b hb).1 h₂
        exact mem_subsetCode.2 ⟨(i,j),(rank_lt i j).2 hab,he.symm⟩
      · intro h
        obtain ⟨⟨i,j⟩,hij,he⟩ := mem_subsetCode.1 h
        exact ⟨v i,(equivShrink A.1.toSet).symm i |>.2,v j,(equivShrink A.1.toSet).symm j |>.2,
          he.symm,d i,(hd i).1,d j,(hd j).1,(uniqueIdx i _ (hd i).1).2 rfl,
          (uniqueIdx j _ (hd j).1).2 rfl,(rank_lt i j).1 hij⟩)
  have hR : R ∈ W := by
    have eqn : (ZFSet.prod A.1 A.1).sep (fun z => z ∈ R) = R := by
      apply ZFSet.ext; intro z; rw [ZFSet.mem_sep]
      refine ⟨And.right,fun h => ⟨?_,h⟩⟩
      obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_subsetCode.1 h
      exact ZFSet.pair_mem_prod.2 ⟨((equivShrink A.1.toSet).symm i).2,((equivShrink A.1.toSet).symm j).2⟩
    exact eqn ▸ HR
  have H := enumerate W₀ v hv (hA.symm ▸ A.2) ⟨R,hR⟩ (fun i j => val_mem_subsetCode (prodCode_injective hv hv) (a := (i,j)))
  rw [hA] at H
  obtain ⟨b,hb,hord,e,hg⟩ := H
  refine ⟨b,?_,hord,e,hg⟩
  have hsmall (i : I) : ordinalValue i ⊆ d i := by
    refine (wellFounded_lt : WellFounded (fun a b : I => a < b)).induction i (C := fun j => ordinalValue j ⊆ d j) ?_
    intro i ih
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_ordinalValue_iff.1 hz
    have hjord : (ordinalValue j).IsOrdinal :=
        carrier_isOrdinal.mem (mem_subsetCode.2 ⟨j,Set.mem_univ _,rfl⟩)
    exact hjord.mem_of_subset_of_mem (ho.mem (hd i).1) (ih j hj) ((rank_lt j i).1 hj)
  intro z hz
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 (hb ▸ hz)
  have hiord : (ordinalValue i).IsOrdinal :=
    carrier_isOrdinal.mem (mem_subsetCode.2 ⟨i,Set.mem_univ _,rfl⟩)
  exact hiord.mem_of_subset_of_mem ho (hsmall i) (hd i).1

/-- A partial function on an ordinal whose image covers A gives an ordinal enumeration of A in ZF⁻. -/
theorem ZFMinus.wellOrder_of_cover (W₀ : ZFMinus W) (A o g : W) (ho : o.1.IsOrdinal)
    (hfun : ∀ i x y, ZFSet.pair i x ∈ g.1 → ZFSet.pair i y ∈ g.1 → x = y)
    (hcov : ∀ x ∈ A.1, ∃ i ∈ o.1, ZFSet.pair i x ∈ g.1) :
    ∃ b : W, b.1.IsOrdinal ∧ ∃ e : b.1.toSet ≃ A.1.toSet,
      graph (fun x : b.1.toSet => x.1) (fun x => (e x).1) ∈ W := by
  obtain ⟨b,_,hb,e,he⟩ := W₀.bounded_wellOrder_of_cover A o g ho hfun hcov
  exact ⟨b,hb,e,he⟩

end
end Forcing.SetFormula
