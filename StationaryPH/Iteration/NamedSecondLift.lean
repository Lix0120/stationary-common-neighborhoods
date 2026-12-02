import StationaryPH.Forcing.InnerLift
import StationaryPH.Iteration.ClosedMasterIteration

namespace Threading.Material.AuxiliaryModel
open Set Cardinal FirstOrder Extraction Extraction.InternalSets Forcing Forcing.SetFormula Levy
universe u
noncomputable section
variable {ν κ : Cardinal.{u}} {V N : Set ZFSet.{u}} {B : WeakCompactModel V κ} {E : Levy.Embedding ν κ B.carrier.toSet N}
variable {G : Set E.cut.P.Condition} {A : Type u} [AddCommGroup A] [Countable A] {c : A ↪ ZFSet.{u}}
variable {r : Set (Approx κ.ord.toType A)} {x : ZFSet.{u}}
private abbrev code := Approx.code (entryCoding (K := κ.ord.toType) c)

/-- Both forced lifts in Lemma 7.4, on the countably closed two-step auxiliary forcing. -/
theorem named_second_lift (a : AuxiliaryModel V ν κ B N E.cut.P G c r x) (v : ZFCMinus V)
    (hk : ordinalSet κ ∈ V) (hn : ν.IsRegular) (hu : ℵ₁ ≤ ν) (hc : ∀ b, c b ∈ ordinalSet κ) :
    let W := extension B.carrier.toSet E.cut.P.code G
    let W' := extension W (code (c := c)) r
    ∃ (Q : Type u) (_ : Preorder Q) (_ : OrderTop Q), ClosedBelow (ℵ₁ : Cardinal.{u}) (univ : Set Q) ∧
      Nonempty (ForcedEmbedding W' κ Q ⊤) := by
  intro W W'
  letI := Cardinal.toTypeOrderBot (aleph0_pos.trans_le (E.infinite.trans E.lt.le)).ne'
  letI := Cardinal.noMaxOrder (E.infinite.trans E.lt.le)
  letI := a.small_target
  obtain ⟨high,closed,J,j,target,_,ground,_,_,_,inM⟩ := a.first_lift_with_master_name v hk hn hu
  let m := masterName E c high a.generic_approx.dir a.generic_approx.up
  let d : W := ⟨_,a.approximations.carrier⟩
  let D := (j.image d).1
  have hm : m.ForcesMem D ⊤ := master_forced_mem E c high a.generic_approx.dir a.generic_approx.up j hc a.coefficients a.subtraction a.approximations.carrier inM
  have below (p) (hp : p ∈ r) := master_forced_below E c high a.generic_approx.dir a.generic_approx.up j hc p hp (a.approximations.conditions p)
  let Q := NameIteration.Condition D m
  let π := NameIteration.firstProjection D m
  let jQ := π.embedding j
  let H := NameIteration.secondFilter D m
  have cl : ClosedBelow (ℵ₁ : Cardinal.{u}) (univ : Set Q) := by
    apply j.closed_iteration_of_image (code (c := c)) a.approximations.carrier (fun _ _ => Approx.code_subset _)
      (Approx.countably_closed (a.successor ▸ isRegular_succ hn.1) (E.infinite.trans_lt E.lt)) (E.infinite.trans_lt E.lt) closed _ _ hm
    rw [target]
    exact J.check_omega_closure E.targetR E.target E.cut.R.code_injective (closedOmega_of_closedSequences aleph0_lt_aleph_one a.target_closed) closed
  have inc : B.carrier.toSet ⊆ W := ground_subset_extension E.source (E.sourceP.conditions ⊤) (a.generic_source.top_mem E.sourceP)
  have gr (z : B.carrier.toSet) : (jQ.image ⟨z.1,inc z.2⟩).1.ForcesEq (check (E.j z).1) ⊤ :=
    Name.forcesEq_trans ((π.eq_iff _ _ ⊤).2 (Name.forcesEq_mono le_top (ground z))) (π.check_eq _ _)
  have g : jQ.GenericName (jQ.innerCarrier a.approximations) H := NameIteration.genericName_secondFilter j (j.image d) m hm
  have contains (p) (hp : p ∈ r) : (jQ.image ⟨_,a.approximations.conditions p⟩).1.ForcesMem H ⊤ :=
    NameIteration.image_mem_secondFilter j d m (ZFSet.mem_range.2 ⟨p,rfl⟩) (below p hp)
  have topcode : (code (c := c) (⊤ : Approx κ.ord.toType A)) = ∅ := Approx.code_top _
  have ht : code (c := c) (⊤ : Approx κ.ord.toType A) ∈ B.carrier.toSet := topcode ▸ E.source.empty_mem
  have fixed_top : (E.j ⟨_,ht⟩).1 = code (c := c) (⊤ : Approx κ.ord.toType A) := by
    rw [← Elementary.map_val,topcode]
    exact E.fixed ∅ ((ordinalSet_isOrdinal κ).mem_trans ZFSet.omega_zero (omega_mem_ordinalSet (E.infinite.trans_lt E.lt)))
  have ek : ordinalSet κ = kappaSet κ := range_eq_subsetCode _
  have hkM : kappaSet κ ∈ B.carrier.toSet := ek ▸ E.kappa_mem
  have fix (i : κ.ord.toType) (hi : vertex κ i ∈ B.carrier.toSet) : (E.j ⟨_,hi⟩).1 = vertex κ i :=
    (Elementary.map_val E.j hi).symm.trans (E.fixed _ (ZFSet.mem_range.2 ⟨i,rfl⟩))
  have moved : kappaSet κ ∈ (E.j ⟨_,hkM⟩).1 := by simpa only [← ek] using E.moved
  exact ⟨Q,inferInstance,inferInstance,cl,⟨jQ.liftGeneric a.approximations (Approx.code_injective _) (fun _ _ => Approx.code_subset _)
    (a.generic_approx_source v) g contains E.source E.target.transitive E.j inc gr ht fixed_top hkM fix moved⟩⟩

end
end Threading.Material.AuxiliaryModel
