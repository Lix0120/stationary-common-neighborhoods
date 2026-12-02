import StationaryPH.Coherence.Integration

namespace Coherence.CoverCech
open Set Order OrdinalCovers CanonicalSections Chains FreeAbelianGroup
universe u v
noncomputable section
variable {K : Type u} [LinearOrder K] [OrderBot K] [WellFoundedLT K] [SuccOrder K] [NoMaxOrder K]
    [TopologicalSpace K] [OrderTopology K] {A : Type v} [AddCommGroup A] {n : ℕ}

def integralCycle (z : Cech.cocycles K A (n+1)) : Cycle.{u,v,u} K A (n+1) :=
  ⟨K,initialCover K,integralCochain z.val,by rw [integralCochain_d,z.prop,integralCochain_zero]⟩

omit [LinearOrder K] [OrderBot K] [WellFoundedLT K] [SuccOrder K] [NoMaxOrder K] [OrderTopology K] in
private theorem addClass {U : Cover K K} (a b : Cochains U A (n+2))
    (ha : differential a = 0) (hb : differential b = 0) (hs : differential (a+b) = 0) :
    classOf (⟨K,U,a+b,hs⟩ : Cycle K A (n+1)) = classOf ⟨K,U,a,ha⟩ + classOf ⟨K,U,b,hb⟩ := by
  have h : (of (⟨K,U,a+b,hs⟩ : Cycle K A (n+1)) - of ⟨K,U,a,ha⟩ - of ⟨K,U,b,hb⟩) ∈
      AddSubgroup.closure {g | Relation K A (n+1) g} := AddSubgroup.subset_closure (Relation.add U a b ha hb hs)
  have E : classOf (⟨K,U,a+b,hs⟩ : Cycle K A (n+1)) - classOf ⟨K,U,a,ha⟩ - classOf ⟨K,U,b,hb⟩ = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 h
  exact (sub_eq_iff_eq_add.1 (sub_eq_zero.1 E)).trans (add_comm _ _)

def integralCycleHom : Cech.cocycles K A (n+1) →+ cohomology.{u,v,u} K A (n+1) :=
  AddMonoidHom.mk' (fun z => classOf (integralCycle z)) (by
    intro z w
    have cz : differential (integralCochain z.val) = 0 := (integralCycle z).closed
    have cw : differential (integralCochain w.val) = 0 := (integralCycle w).closed
    have hs : differential (integralCochain z.val + integralCochain w.val) = 0 := by rw [differential_add,cz,cw,add_zero]
    have he : integralCycle (z+w) =
        ⟨K,initialCover K,integralCochain z.val + integralCochain w.val,hs⟩ := by
      unfold integralCycle
      congr 1; exact integralCochain_add z.val w.val
    change classOf (integralCycle (z+w)) = _
    rw [he]
    exact addClass _ _ cz cw hs)

/-- Integration of finite-support classes with zero constant term on the compact initial intervals. -/
def integralHom : Cech.cohomology K A (n+1) →+ cohomology.{u,v,u} K A (n+1) :=
  QuotientAddGroup.lift (Cech.coboundary (K := K) (A := A) n).range integralCycleHom (by
    rintro z ⟨a,rfl⟩
    apply (QuotientAddGroup.eq_zero_iff _).2
    apply AddSubgroup.subset_closure
    exact Relation.exact _ (integralCochain a) (integralCochain_d a))

private def homotopyFamily (z : Cech.cocycles K A (n+1)) : Family K A (n+1) := fun x t =>
  evaluate z.val.val x (homotopy label (n+1) (of (fun j => (t j).1)))

omit [WellFoundedLT K] [NoMaxOrder K] [TopologicalSpace K] [OrderTopology K] in
private theorem homotopyFamily_finite (z : Cech.cocycles K A (n+1)) : ModFinite (homotopyFamily z) 0 := by
  intro s
  exact ((evaluate_finite z.val.val z.val.prop (homotopy label (n+1) (of s))).preimage
    (f := (Subtype.val : Below s → K)) Subtype.val_injective.injOn)

private def constIndices (b : K) : LocallyConstant K K := LocallyConstant.const _ b

omit [OrderBot K] [WellFoundedLT K] in
private theorem constIndices_mem (b x : K) (h : x ≤ b) : x ∈ (initialCover K).obj (constIndices b x) := h

private theorem homotopy_eq (z : Cech.cocycles K A (n+1)) : d (homotopyFamily z) =
    (jumpCycle constIndices constIndices_mem (integralCycle z).val (integralCycle z).closed).val.val - z.val.val := by
  funext x t
  let s : Raw K (n+2) := fun j => (t j).1
  have hs (j) : x < s j := (t j).2
  have hm : Monotone s := fun _ _ h => t.monotone h
  have e := congrArg (evaluate z.val.val x) (boundary_homotopy label (n+1) (of s))
  have hz : d z.val.val = 0 := congrArg Subtype.val z.prop
  have H : homotopy label _ (of s) ∈ carrier (n+3) x (label s) :=
    homotopy_mem (r := n+2) (fun t _ j => le_label t j) (fun t _ j => (label_face_lt t j).le) _ s le_rfl hm x hs
  rw [map_add,evaluate_boundary_zero z.val.val hz H,zero_add,map_sub,evaluate_of,value_embedding] at e
  rw [boundary_of,map_sum,map_sum] at e
  simp only [map_zsmul] at e
  apply e.trans
  apply congrArg (· - z.val.val x t)
  change evaluate z.val.val x _ = onInitial constIndices constIndices_mem (integralCycle z).val s (succ x) -
      onInitial constIndices constIndices_mem (integralCycle z).val s x
  rw [onInitial_apply _ _ _ _ _ (fun j => succ_le_of_lt (hs j)),onInitial_apply _ _ _ _ _ (fun j => (hs j).le)]
  exact (integral_jump z.val s x hs).symm

/-- In every positive degree, the jump homomorphism is a left inverse to integration. -/
theorem jumpHom_integralHom (c : Cech.cohomology K A (n+1)) :
    jumpHom (integralHom c) = c := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (Cech.coboundary (K := K) (A := A) n).range c
  change jumpHom (classOf (integralCycle z)) = _
  rw [jumpHom_classOf,show jumpClass (integralCycle z) = _ from
    jumpClass_eq constIndices constIndices_mem (integralCycle z).val (integralCycle z).closed]
  apply QuotientAddGroup.eq_iff_sub_mem.2
  exact ⟨⟨homotopyFamily z,homotopyFamily_finite z⟩,Subtype.ext (Subtype.ext (homotopy_eq z))⟩

theorem integralHom_injective : Function.Injective (integralHom (K := K) (A := A) (n := n)) :=
  (show Function.LeftInverse jumpHom integralHom from jumpHom_integralHom).injective

/-- A nonzero initial-segment class gives a nonzero Čech class with locally constant coefficients. -/
theorem nontrivial_of_initial (h : Nontrivial (Cech.cohomology K A (n+1))) :
    Nontrivial (cohomology.{u,v,u} K A (n+1)) := by
  obtain ⟨x,y,hxy⟩ := h.exists_pair_ne
  exact ⟨⟨integralHom x,integralHom y,fun e => hxy (integralHom_injective e)⟩⟩

theorem ordinal_nontrivial_of_initial {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (h : Nontrivial (Cech.cohomology κ.ord.toType A (n+1))) : Nontrivial (ordinalCohomology κ.ord A (n+1)) := by
  letI := Cardinal.toTypeOrderBot (Cardinal.aleph0_pos.trans_le hκ).ne'
  letI := Cardinal.noMaxOrder hκ
  letI := Preorder.topology κ.ord.toType
  haveI : OrderTopology κ.ord.toType := ⟨rfl⟩
  exact nontrivial_of_initial h

end
end Coherence.CoverCech
