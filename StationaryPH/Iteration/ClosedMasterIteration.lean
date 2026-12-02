import StationaryPH.Iteration.IntrinsicMaster
import StationaryPH.Iteration.ClosureFormula

namespace Threading.Material
open Set Cardinal FirstOrder Extraction Extraction.InternalSets Forcing Forcing.SetFormula Levy
universe u
noncomputable section
variable {ν κ : Cardinal.{u}} {V : Set ZFSet.{u}} {A : Type u} [AddCommGroup A] [Countable A]

/-- Lemma 7.4, countable closure of the auxiliary two-step forcing, in the final approximation extension. -/
theorem intrinsic_collapse_closed_iteration (v : ZFCMinus V) (pw : HasPowerSet V) (R : WeaklyCompactIn V κ)
    (hn : ν.IsRegular) (hu : ℵ₀ < ν) (hlt : ν < κ) (c : A ↪ ZFSet.{u}) (hc : ∀ b, c b ∈ ordinalSet κ)
    (coeff : ZFSet.range c ∈ V) (subV : groupSub c ∈ V) :
    let D := Levy.collapse v ν (aleph0_pos.trans_le hn.1) (ordinalSet ν) (ordinalSet κ)
    ∀ G : Set D.Condition, GenericOver V D.code G →
      let V₁ := extension V D.code G
      let w := fun p : InternalApprox (κ := κ) V₁ c => p.1.code (entryCoding c)
      ∀ r : Set (InternalApprox (κ := κ) V₁ c), GenericOver V₁ w r → extension V₁ w r = Set.univ →
      ∀ x, HasHereditarySizeLE κ x →
      ∃ (B : WeakCompactModel V κ) (N : Set ZFSet.{u}) (E : Levy.Embedding ν κ B.carrier.toSet N) (F : Set E.cut.P.Condition),
        E.cut.P = D ∧ (∀ T : Set ZFSet.{u}, extension T E.cut.P.code F = extension T D.code G) ∧
        ∃ a : AuxiliaryModel V ν κ B N E.cut.P F c (Subtype.val '' r) x,
          letI := Cardinal.toTypeOrderBot (aleph0_pos.trans_le (E.infinite.trans E.lt.le)).ne'
          letI := Cardinal.noMaxOrder (E.infinite.trans E.lt.le)
          letI := a.small_target
          ∃ high : ∀ i, ∃ t ∈ (Subtype.val '' r : Set (Approx κ.ord.toType A)), i ≤ t.height,
            ClosedBelow (ℵ₁ : Cardinal.{u}) (univ : Set (AuxiliaryOrder E high)) ∧
            ∃ (J : GenericFilterName N E.cut.R.code (AuxiliaryOrder E high))
              (j : ForcedEmbedding (extension B.carrier.toSet E.cut.P.code F) κ (AuxiliaryOrder E high) ⊤),
              j.target = J.model ∧
              let m := masterName E c high a.generic_approx.dir a.generic_approx.up
              m.ForcesMem (j.image ⟨_,a.approximations.carrier⟩).1 ⊤ ∧
              ClosedBelow (ℵ₁ : Cardinal.{u}) (univ : Set (NameIteration.Condition (j.image ⟨_,a.approximations.carrier⟩).1 m)) ∧
              ∀ t ∈ Subtype.val '' r, (j.image ⟨_,a.approximations.conditions t⟩).1.ForcesSubset m ⊤ := by
  intro D G gen V₁ w r gr amb x hx
  obtain ⟨B,N,E,F,eq,ext,a⟩ := intrinsic_collapse_ultrapower v pw R hn hu hlt c hc coeff subV G gen r gr amb x hx
  refine ⟨B,N,E,F,eq,ext,a,?_⟩
  letI := Cardinal.toTypeOrderBot (aleph0_pos.trans_le (E.infinite.trans E.lt.le)).ne'
  letI := Cardinal.noMaxOrder (E.infinite.trans E.lt.le)
  letI := a.small_target
  have hν : ℵ₁ ≤ ν := succ_aleph0 ▸ Order.succ_le_of_lt hu
  obtain ⟨high,closed,J,j,target,_,_,master,below⟩ := a.first_lift_with_master v R.mem hn hν hc
  refine ⟨high,closed,J,j,target,master,?_,below⟩
  apply j.closed_iteration_of_image (Approx.code (entryCoding c)) a.approximations.carrier
    (fun _ _ => Approx.code_subset _) (Approx.countably_closed (a.successor ▸ isRegular_succ hn.1) (E.infinite.trans_lt E.lt))
    (E.infinite.trans_lt E.lt) closed _ _ master
  rw [target]
  exact J.check_omega_closure E.targetR E.target E.cut.R.code_injective
    (closedOmega_of_closedSequences aleph0_lt_aleph_one a.target_closed) closed

end
end Threading.Material
