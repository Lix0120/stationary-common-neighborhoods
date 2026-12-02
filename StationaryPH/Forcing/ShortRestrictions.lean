import StationaryPH.Forcing.BooleanWitness
import StationaryPH.Forcing.SeedComplete
import StationaryPH.Descent.Distributive
import StationaryPH.Descent.Names

namespace Forcing
open Set Cardinal Extraction Extraction.InternalSets
universe u
noncomputable section
variable {Λ : Cardinal.{u}} {Q : Type u} [Preorder Q] [OrderTop Q]

/-- Closure of Q decides a name for a sequence of at most λ elements of a ground set. -/
theorem decide_checked_sequence (hc : ClosedBelow (Order.succ Λ) (univ : Set Q))
    {J : Type u} (hJ : #J ≤ Λ) (σ : J → Name Q) (D : ZFSet.{u}) (p : Q)
    (h : ∀ j, (σ j).ForcesMem (check D) p) :
    ∀ q ≤ p, ∃ s ≤ q, ∃ f : J → D.toSet, ∀ i, (σ i).ForcesEq (check (f i).1) s := by
  intro q hq
  let C (i : J) := {r : Iic q | ∃ x : D.toSet, (σ i).ForcesEq (check x.val) r.val}
  have hl (i : J) : IsLowerSet (C i) := fun _ _ h ⟨x,hx⟩ => ⟨x,Name.forcesEq_mono h hx⟩
  have hd (i : J) (r : Iic q) : ∃ s ≤ r, s ∈ C i := by
    obtain ⟨t,ht,x,hx,heq⟩ := Name.dense_check_eq (h i) r.val (r.2.trans hq)
    exact ⟨⟨t,ht.trans r.2⟩,ht,⟨x,hx⟩,heq⟩
  obtain ⟨s,_,hs⟩ := Descent.distributive_of_closed (Descent.closedBelow_cone q hc) J (Order.lt_succ_iff.2 hJ) C hl hd ⟨q,le_rfl⟩
  choose f hf using hs
  exact ⟨s.val,s.2,f,hf⟩

theorem range_forcesEq_check {J : Type u} (σ : J → Name Q) (f : J → ZFSet.{u}) (s : Q)
    (hf : ∀ i, (σ i).ForcesEq (check (f i)) s) :
    (Name.mk J σ (fun _ => ⊤)).ForcesEq (check (ZFSet.range f)) s := by
  let t := ZFSet.range f
  rw [check_eq]

  constructor
  · intro i r hr _
    let x : t.toSet := ⟨f i,ZFSet.mem_range.2 ⟨i,rfl⟩⟩
    refine ⟨r,le_rfl,equivShrink t.toSet x,le_top,?_⟩
    change (σ i).ForcesEq (check ((equivShrink t.toSet).symm (equivShrink t.toSet x)).val) r
    rw [Equiv.symm_apply_apply]
    exact Name.forcesEq_mono hr (hf i)
  · intro x r hr _
    obtain ⟨i,hi⟩ := ZFSet.mem_range.1 ((equivShrink t.toSet).symm x).2
    refine ⟨r,le_rfl,i,le_top,?_⟩
    change (σ i).ForcesEq (check ((equivShrink t.toSet).symm x).val) r
    rw [← hi]
    exact Name.forcesEq_mono hr (hf i)

/-- The range of the short enumerating name is forced equal to a ground set of size at most λ. -/
theorem decide_checked_range (hc : ClosedBelow (Order.succ Λ) (univ : Set Q))
    {J : Type u} (hJ : #J ≤ Λ) (σ : J → Name Q) (D : ZFSet.{u}) (p : Q)
    (h : ∀ j, (σ j).ForcesMem (check D) p) :
    ∀ q ≤ p, ∃ s ≤ q, ∃ t : ZFSet.{u}, t ⊆ D ∧ #(Shrink.{u} t.toSet) ≤ Λ ∧
      (Name.mk J σ (fun _ => ⊤)).ForcesEq (check t) s := by
  intro q hq
  obtain ⟨s,hs,f,hf⟩ := decide_checked_sequence hc hJ σ D p h q hq
  let t := ZFSet.range (fun i => (f i).1)
  refine ⟨s,hs,t,?_,(card_range_le _).trans hJ,?_⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hz
    exact (f i).2
  · exact range_forcesEq_check σ _ s hf

omit [Preorder Q] [OrderTop Q] in
/-- Every ground restriction of size at most λ is in W. -/
theorem small_restriction_mem {κ : Cardinal.{u}} {W : Set ZFSet.{u}} (W₀ : SetFormula.ZFCMinus W)
    (hk : kappaSet κ ∈ W) (hΛ : Λ < κ) (hW : ClosedSequences W (Order.succ Λ))
    (t : Set (κ.ord.toType × Λ.ord.toType)) (ht : #t ≤ Λ) : subsetCode Descent.entry t ∈ W := by
  let δ := (#t).ord
  have hδ : δ < (Order.succ Λ).ord := Cardinal.ord_lt_ord.2 (Order.lt_succ_iff.2 ht)
  obtain ⟨e⟩ : Nonempty (δ.toType ≃ t) := Cardinal.eq.mp (mk_ord_toType _)
  let k := Ordinal.principalSegToType (Cardinal.ord_lt_ord.2 hΛ)
  have hval (i : κ.ord.toType) : vertex κ i ∈ W := W₀.transitive hk (mem_subsetCode.2 ⟨i,trivial,rfl⟩)
  have hf (i : δ.toType) : Descent.entry (e i).1 ∈ W := by
    apply W₀.pairCode_mem (hval _)
    rw [← ordinalValue_principal k (e i).1.2]; exact hval _
  have h := W₀.separationReplacement.range_mem (hW δ hδ _ hf)
  rw [graphRange_graph] at h
  have he : ZFSet.range (fun i => Descent.entry (e i).1) = subsetCode Descent.entry t := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_range,mem_subsetCode]
    exact ⟨fun ⟨i,hi⟩ => ⟨_,(e i).2,hi⟩,fun ⟨a,ha,hz⟩ => ⟨e.symm ⟨a,ha⟩,by simpa using hz⟩⟩
  exact he ▸ h

end
end Forcing
