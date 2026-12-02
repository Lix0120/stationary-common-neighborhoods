import StationaryPH.Square.LReflection
import StationaryPH.Forcing.InternalWellFounded

namespace Square.Constructible
open Set Forcing Forcing.SetFormula FirstOrder Extraction.InternalSets
open scoped Ordinal
universe u
noncomputable section

theorem level_mem_universeL (α : Ordinal.{u}) : level α ∈ universeL :=
  ⟨Order.succ α,by rw [level_succ]; exact self_mem_Def _⟩

theorem stage_for {I : Type*} [Small.{u} I] (v : I → universeL.{u}) :
    ∃ α, ∀ i, (v i).1 ∈ level α :=
  ⟨⨆ i, (v i).2.choose,fun i => level_mono (Ordinal.le_iSup _ i) (v i).2.choose_spec⟩

/-- In Def(A), a formula with any set of free variables requires only its finitely
many parameters occurring in the formula. -/
theorem definable_subset {A x : ZFSet.{u}} {α : Type} (hx : x ⊆ A)
    (φ : Fml (Unit ⊕ α)) (p : α → A.toSet)
    (h : ∀ y : A.toSet, y.1 ∈ x ↔ φ.Realize (Sum.elim (fun _ => y) p)) :
    x ∈ Def A := by
  classical
  by_cases ne : Nonempty A.toSet
  · let S := φ.freeVarFinset
    let e := Fintype.equivFin S
    let r (t : S) : Unit ⊕ Fin (Fintype.card S) := t.1.elim (fun _ => Sum.inl ()) (fun _ => Sum.inr (e t))
    let q (j : Fin (Fintype.card S)) : A.toSet := (e.symm j).1.elim (fun _ => ne.some) p
    refine mem_Def.2 ⟨hx,Fintype.card S,Language.Formula.relabel r (φ.restrictFreeVar id),q,fun y => ?_⟩
    rw [Language.Formula.realize_relabel,h y]
    apply Iff.symm
    apply Language.BoundedFormula.realize_restrictFreeVar
    intro t
    rcases t with ⟨z,hz⟩
    cases z <;> simp [r,q]
  · refine mem_Def.2 ⟨hx,0,⊥,Fin.elim0,fun y => (ne ⟨y⟩).elim⟩

private theorem empty_mem : (∅ : ZFSet.{u}) ∈ universeL := by
  rw [← level_zero]; exact level_mem_universeL _

theorem separation : Separation universeL.{u} where
  separate {α} φ p a := by
    let v : (Unit ⊕ α) → universeL := Sum.elim (fun _ => a) p
    obtain ⟨β,hm⟩ := stage_for v
    obtain ⟨δ,hβ,j,hj⟩ := elementary_levels β
    let a' : (level δ).toSet := ⟨a.1,level_mono hβ.le (hm (Sum.inl ()))⟩
    let p' (i : α) : (level δ).toSet := ⟨(p i).1,level_mono hβ.le (hm (Sum.inr i))⟩
    let b := a.1.sep fun z => ∃ h : z ∈ universeL, φ.Realize (Sum.elim (fun _ => (⟨z,h⟩ : universeL)) p)
    have hh (z : universeL) : z.1 ∈ b ↔ z.1 ∈ a.1 ∧ φ.Realize (Sum.elim (fun _ => z) p) := by
      simp only [b,ZFSet.mem_sep]
      exact and_congr_right' ⟨fun ⟨_,h⟩ => h,fun h => ⟨z.2,h⟩⟩
    let ψ : Fml (Unit ⊕ (Unit ⊕ α)) := isMem (Sum.inl ()) (Sum.inr (Sum.inl ())) ⊓
      φ.relabel (Sum.elim (fun _ => Sum.inl ()) (fun i => Sum.inr (Sum.inr i)))
    have hDef : b ∈ Def (level δ) := by
      apply definable_subset (fun _ h => (level_transitive δ _ a'.2) ((ZFSet.mem_sep.1 h).1)) ψ (Sum.elim (fun _ => a') p')
      intro z
      have eq : j ∘ (Sum.elim (fun _ : Unit => z) p') = Sum.elim (fun _ => j z) p := by
        funext t; cases t with
        | inl k => rfl
        | inr i => exact Subtype.ext (hj (p' i))
      have H := j.map_formula φ (Sum.elim (fun _ : Unit => z) p')
      rw [eq] at H
      have he : z.1 ∈ b ↔ z.1 ∈ a.1 ∧ φ.Realize (Sum.elim (fun _ => j z) p) := by
        simpa only [hj] using hh (j z)
      rw [he]
      simp only [ψ,Language.Formula.realize_inf,realize_isMem,Language.Formula.realize_relabel]
      have e : Sum.elim (fun _ : Unit => z) (Sum.elim (fun _ : Unit => a') p') ∘
          Sum.elim (fun _ : Unit => Sum.inl ()) (fun i => Sum.inr (Sum.inr i)) = Sum.elim (fun _ => z) p' := by
        funext i; cases i <;> rfl
      rw [e]; exact and_congr_right' H
    exact ⟨⟨b,Order.succ δ,level_succ δ ▸ hDef⟩,hh⟩

theorem collection : Collection universeL.{u} where
  collect φ p a total := by
    choose y hy using fun z : a.1.toSet => total ⟨z.1,universeL_transitive a.2 z.2⟩ z.2
    obtain ⟨β,hβ⟩ := stage_for y
    exact ⟨⟨level β,level_mem_universeL β⟩,fun z hz => ⟨y ⟨z.1,hz⟩,hβ _,hy ⟨z.1,hz⟩⟩⟩

private theorem pair_mem {a b : ZFSet.{u}} (ha : a ∈ universeL) (hb : b ∈ universeL) :
    ({a,b} : ZFSet.{u}) ∈ universeL := by
  obtain ⟨α,ha⟩ := ha
  obtain ⟨β,hb⟩ := hb
  let δ := max α β
  let p : Bool → (level δ).toSet := Bool.rec ⟨a,level_mono (le_max_left _ _) ha⟩ ⟨b,level_mono (le_max_right _ _) hb⟩
  refine ⟨Order.succ δ,?_⟩
  rw [level_succ]
  apply definable_subset (fun z hz => ?_) (isEq (Sum.inl ()) (Sum.inr false) ⊔ isEq (Sum.inl ()) (Sum.inr true)) p
  · intro z; simpa only [Language.Formula.realize_sup,realize_isEq] using (ZFSet.mem_pair (x := z.1) (y := a) (z := b))
  · rcases ZFSet.mem_pair.1 hz with rfl | rfl
    · exact (p false).2
    · exact (p true).2

private theorem union_mem {a : ZFSet.{u}} (ha : a ∈ universeL) : ZFSet.sUnion a ∈ universeL := by
  obtain ⟨α,ha⟩ := ha
  have tr : Transitive (level α).toSet := fun {_ _} h hy => level_transitive α _ h hy
  refine ⟨Order.succ α,?_⟩
  rw [level_succ]
  apply definable_subset (fun z hz => ?_) (exIn (Sum.inr ()) fun l t => isMem (l (Sum.inl ())) t) (fun _ => ⟨a,ha⟩)
  · intro z
    simp only [realize_exIn tr,realize_isMem,extend,Sum.elim_inl,Sum.elim_inr,ZFSet.mem_sUnion,exists_prop]
  · obtain ⟨b,hb,h⟩ := ZFSet.mem_sUnion.1 hz
    exact tr (tr ha hb) h

private theorem omega_mem : (ZFSet.omega : ZFSet.{u}) ∈ universeL := by
  have o : ZFSet.omega.IsOrdinal := by
    rw [← range_natCode_omega]
    letI : WellFoundedLT (ULift.{u} ℕ) := ⟨InvImage.wf ULift.down Nat.lt_wfRel.wf⟩
    have hm : ZFSet.range natCode.{u} = subsetCode (ordinalValue (K := ULift.{u} ℕ)) univ := by
      apply ZFSet.ext; intro z
      rw [ZFSet.mem_range,mem_subsetCode]
      exact ⟨fun ⟨n,h⟩ => ⟨ULift.up n,trivial,(ordinalValue_nat n).trans h⟩,
        fun ⟨⟨n⟩,_,h⟩ => ⟨n,(ordinalValue_nat n).symm.trans h⟩⟩
    rw [hm]
    exact carrier_isOrdinal
  exact ordinal_rank_eq o ▸ ordinal_mem_universeL _

/-- The constructible universe satisfies ZF without Power Set, with Collection. -/
theorem zfMinus : ZFMinus universeL.{u} :=
  { separation, collection with
    transitive := universeL_transitive
    empty_mem := empty_mem
    pair_mem := pair_mem
    union_mem := union_mem
    infinity := omega_mem }

/-- The power set computed in L is a member of L. -/
theorem powerSet {a : ZFSet.{u}} (ha : a ∈ universeL) :
    a.powerset.sep (· ∈ universeL) ∈ universeL := by
  let b := a.powerset.sep (· ∈ universeL)
  obtain ⟨β,hβ⟩ := stage_for (fun x : b.toSet => (⟨x.1,(ZFSet.mem_sep.1 x.2).2⟩ : universeL))
  have h := separation.sep_mem universeL_transitive (isSubset (Sum.inl ()) (Sum.inr ()))
    (fun _ => (⟨a,ha⟩ : universeL)) (level_mem_universeL β) (fun y => y ⊆ a)
    (fun _ _ => realize_isSubset universeL_transitive _ _ _)
  have eq : (level β).sep (· ⊆ a) = b := by
    apply ZFSet.ext; intro y
    simp only [b,ZFSet.mem_sep,ZFSet.mem_powerset]
    exact ⟨fun ⟨hy,hys⟩ => ⟨hys,⟨β,hy⟩⟩,fun ⟨hy,hL⟩ => ⟨hβ ⟨y,ZFSet.mem_sep.2 ⟨ZFSet.mem_powerset.2 hy,hL⟩⟩,hy⟩⟩
  change b ∈ universeL
  rwa [← eq]

end
end Square.Constructible
