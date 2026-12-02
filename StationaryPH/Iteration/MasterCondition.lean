import StationaryPH.Iteration.MasterCoherent
import StationaryPH.Iteration.MasterShape
import StationaryPH.Iteration.ChosenMaster

namespace Threading.Material
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {ν κ : Cardinal.{u}} {W M N : Set ZFSet.{u}} {A : Type u} [AddCommGroup A] [Countable A]
variable (E : Levy.Embedding ν κ M N) [OrderBot κ.ord.toType] [NoMaxOrder κ.ord.toType]
variable (c : A ↪ ZFSet.{u}) {r : Set (Approx κ.ord.toType A)} (high : ∀ a, ∃ t ∈ r, a ≤ t.height)
variable (dir : DirectedOn (· ≥ ·) r) (up : IsUpperSet r)

/-- The auxiliary forcing forces the master condition of height κ to be in j(R). -/
theorem master_forced_mem (j : ForcedEmbedding W κ (AuxiliaryOrder E high) ⊤) (hc : ∀ a, c a ∈ Levy.ordinalSet κ)
    (d : ZFSet.range c ∈ W) (sub : groupSub c ∈ W) (R : ZFSet.range (Approx.code (entryCoding (K := κ.ord.toType) c)) ∈ W)
    (hm : (masterName E c high dir up).ForcesMem j.target ⊤) :
    (masterName E c high dir up).ForcesMem (j.image ⟨_,R⟩).1 ⊤ := by
  have hu := E.infinite.trans_lt E.lt
  have hk : Levy.ordinalSet κ = kappaSet κ := range_eq_subsetCode _
  have o : Levy.ordinalSet κ ∈ W := hk.symm ▸ j.kappa_mem
  let m : j.T := ⟨_,hm⟩
  have mv : (check (Levy.ordinalSet κ)).ForcesMem (j.image ⟨_,o⟩).1 ⊤ := by simpa only [hk] using j.moved
  let seed : j.T := ⟨_,j.transitive _ _ ⊤ le_rfl (j.image ⟨_,o⟩).2 mv⟩
  have old (i : κ.ord.toType) : (check (ordinalValue i)).ForcesMem (j.image ⟨_,o⟩).1 ⊤ :=
    Name.forcesMem_congr (j.fixed i _) (Name.forcesEq_refl _ _)
      (j.image_mem (x := j.ord i) (y := ⟨_,o⟩) (ZFSet.mem_range.2 ⟨i,rfl⟩))
  obtain ⟨ed,es⟩ := forced_fixed_group j hu c hc d sub
  have h0 := j.fixed_of_mem_ordinal (x := ⟨∅,j.source.empty_mem⟩)
    ((Levy.ordinalSet_isOrdinal κ).mem_trans ZFSet.omega_zero (Levy.omega_mem_ordinalSet hu))
  let ρ : Fin 6 → j.T := ![m,j.image ⟨_,o⟩,j.image ⟨_,d⟩,j.image ⟨_,sub⟩,j.image ⟨_,j.source.empty_mem⟩,j.image ⟨_,j.source.infinity⟩]
  apply (forced_mem_carrier j c o d sub R m le_rfl).2
  change Holds j.T (conditionF 0 1 2 3 4 5) ρ ⊤
  unfold conditionF
  apply (holds_exIn _ _ _ _).2
  intro q hq
  refine ⟨q,le_rfl,seed,Name.forcesMem_mono hq mv,?_⟩
  let η := addArg ρ seed
  let s : Fin 6 ⊕ Unit := .inl 0
  let k : Fin 6 ⊕ Unit := .inl 1
  let H : Fin 6 ⊕ Unit := .inr ()
  let D : Fin 6 ⊕ Unit := .inl 2
  let S : Fin 6 ⊕ Unit := .inl 3
  have shape := holds_master_shape E c high dir up j η s k H D (.inl 4) q rfl (Name.forcesEq_refl _ _)
    (Name.forcesEq_mono hq ed) (Name.forcesEq_mono hq h0) (fun i => Name.forcesMem_mono hq (old i)) (Name.forcesMem_mono hq mv) hc
  have total := master_total E c high dir up j η s k H D q rfl (Name.forcesEq_refl _ _) (Name.forcesEq_mono hq ed)
  have coherent := master_coherent E hu c high dir up j η s k H D S (.inl 5) q rfl
    (Name.forcesEq_refl _ _) (Name.forcesEq_mono hq ed) (Name.forcesEq_mono hq es) (Name.forcesEq_refl _ _)
  exact (holds_inf _ _ _ _).2 ⟨(holds_inf _ _ _ _).2 ⟨(holds_inf _ _ _ _).2 shape,total⟩,coherent⟩

omit [Countable A] in
/-- Reverse inclusion in the image order for each condition of the approximation filter. -/
theorem master_forced_below (j : ForcedEmbedding W κ (AuxiliaryOrder E high) ⊤) (hc : ∀ a, c a ∈ Levy.ordinalSet κ)
    (t : Approx κ.ord.toType A) (ht : t ∈ r) (mt : t.code (entryCoding c) ∈ W) :
    (j.image ⟨_,mt⟩).1.ForcesSubset (masterName E c high dir up) ⊤ := by
  intro y q hq hy
  apply old_entry_mem_master E c high dir up t ht ⊤ y q hq
  exact Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_mono hq
    (forced_fixed_code j (E.infinite.trans_lt E.lt) c hc t mt)) hy

end
end Threading.Material

namespace Threading.Material.AuxiliaryModel
open Set Cardinal FirstOrder Extraction Extraction.InternalSets Forcing Forcing.SetFormula
universe u
noncomputable section
variable {ν κ : Cardinal.{u}} {V N : Set ZFSet.{u}} {B : Levy.WeakCompactModel V κ} {E : Levy.Embedding ν κ B.carrier.toSet N}
variable {G : Set E.cut.P.Condition} {A : Type u} [AddCommGroup A] [Countable A] {c : A ↪ ZFSet.{u}}
variable {r : Set (Approx κ.ord.toType A)} {x : ZFSet.{u}}
private abbrev code := Approx.code (entryCoding (K := κ.ord.toType) c)

/-- The first auxiliary forcing forces an elementary lift and a master condition in its image of R. -/
theorem first_lift_with_master (a : AuxiliaryModel V ν κ B N E.cut.P G c r x) (v : ZFCMinus V)
    (hk : Levy.ordinalSet κ ∈ V) (hn : ν.IsRegular) (hu : ℵ₁ ≤ ν) (hc : ∀ b, c b ∈ Levy.ordinalSet κ) :
    letI := Cardinal.toTypeOrderBot (aleph0_pos.trans_le (E.infinite.trans E.lt.le)).ne'
    letI := Cardinal.noMaxOrder (E.infinite.trans E.lt.le)
    letI := a.small_target
    ∃ high : ∀ i, ∃ t ∈ r, i ≤ t.height,
      ClosedBelow (ℵ₁ : Cardinal.{u}) (Set.univ : Set (AuxiliaryOrder E high)) ∧
      ∃ (J : GenericFilterName N E.cut.R.code (AuxiliaryOrder E high))
        (j : ForcedEmbedding (extension B.carrier.toSet E.cut.P.code G) κ (AuxiliaryOrder E high) ⊤),
        j.target = J.model ∧ (∀ z, (j.image z).1 = J.eval ((E.booleanLift a.generic_source a.generic_target).name z).1) ∧
        (check (subsetCode (code (c := c)) r)).ForcesMem j.target ⊤ ∧
        let m := masterName E c high a.generic_approx.dir a.generic_approx.up
        m.ForcesMem (j.image ⟨_,a.approximations.carrier⟩).1 ⊤ ∧
        ∀ t ∈ r, (j.image ⟨_,a.approximations.conditions t⟩).1.ForcesSubset m ⊤ := by
  letI := Cardinal.toTypeOrderBot (aleph0_pos.trans_le (E.infinite.trans E.lt.le)).ne'
  letI := Cardinal.noMaxOrder (E.infinite.trans E.lt.le)
  letI := a.small_target
  obtain ⟨high,closed,J,j,modl,img,_,filter,_,_,master⟩ := a.first_lift_with_master_name v hk hn hu
  exact ⟨high,closed,J,j,modl,img,filter,
    master_forced_mem E c high a.generic_approx.dir a.generic_approx.up j hc a.coefficients a.subtraction a.approximations.carrier master,
    fun t ht => master_forced_below E c high a.generic_approx.dir a.generic_approx.up j hc t ht (a.approximations.conditions t)⟩

end
end Threading.Material.AuxiliaryModel
