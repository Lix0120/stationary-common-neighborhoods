import StationaryPH.Levy.PartitionRealization
import StationaryPH.Levy.WeakCompactExtension
import StationaryPH.Levy.RamseyExtension

namespace Levy
open Set Cardinal FirstOrder Extraction Extraction.InternalSets Forcing Forcing.SetFormula
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {κ Λ μ ν : Cardinal.{u}}
variable {P : Type u} [Preorder P] [OrderTop P] {w : P → ZFSet.{u}} {G : Set P}

/-- Forcing of the partition principle with the three ground ordinal parameters. -/
def Neighborhood.Forced (n : Neighborhood) (V : Set ZFSet.{u}) (w : P → ZFSet.{u})
    (κ Λ μ : Cardinal.{u}) (q : P) := ∃ a : Fin 3 → internalNames V w,
  (∀ j, (a j).1 = check (![ordinalSet κ,ordinalSet Λ,ordinalSet μ] j)) ∧
    Holds (internalNames V w) (n.principle (0 : Fin 3) 1 2) a q

theorem Neighborhood.condition_of_generic (n : Neighborhood) (m : ZFCMinus V) (p : PosetIn V w)
    (hw : Function.Injective w) (gen : GenericOver V w G)
    (hk : ordinalSet κ ∈ V) (hl : ordinalSet Λ ∈ V) (hd : ordinalSet μ ∈ V)
    (h : ∀ c : PairColoring κ.ord.toType Λ.ord.toType,
      Coding.coloringGraphWith (vertex κ) (vertex Λ) c ∈ extension V w G →
      ∃ (i : Λ.ord.toType) (B : Set κ.ord.toType), subsetCode (vertex κ) B ∈ extension V w G ∧
        ∀ S ⊆ B, #S < μ → subsetCode (vertex κ) S ∈ extension V w G → n.holds (extension V w G) c i B S) :
    ∃ q ∈ G, n.Forced V w κ Λ μ q := by
  let args : Fin 3 → V := ![⟨_,hk⟩,⟨_,hl⟩,⟨_,hd⟩]
  let a j := p.checkInternal m (args j)
  have ht := gen.top_mem p
  let ρ (j : Fin 3) : extension V w G := ⟨(args j).1,ground_subset_extension m (p.conditions ⊤) ht (args j).2⟩
  have hh := (n.realize_principle (p.extension_zfc m hw gen) ρ 0 1 2 rfl rfl rfl).2 h
  obtain ⟨q,hq,hf⟩ := (p.truth_extension m hw gen _ ρ a (fun j => val_check ht (args j).1)).1 hh
  exact ⟨q,hq,a,(by intro j; fin_cases j <;> rfl),hf⟩

private theorem stationaryOver_univ {T : Set κ.ord.toType} : StationaryOver Set.univ T ↔ Stationary T :=
  ⟨fun h C hc => h C trivial hc,fun h C _ hc => h C hc⟩

/-- A condition in the generic filter forces the full coloring assertion of Theorem 1.1. -/
theorem theorem_1_1_forcing_condition (v : ZFCMinus V) (pw : HasPowerSet V) (R : WeaklyCompactIn V κ)
    (hν : ν.IsRegular) (hu : ℵ₀ < ν) (hlt : ν < κ) (hL : ℵ₀ ≤ Λ) (hl : Λ < ν) :
    let D := collapse v ν (aleph0_pos.trans_le hν.1) (ordinalSet ν) (ordinalSet κ)
    ∀ (G : Set D.Condition), GenericOver V D.code G → extension V D.code G = Set.univ →
      ∃ q ∈ G, Neighborhood.pattern.Forced V D.code κ Λ κ q := by
  intro D G gen hW
  have sm {δ} (hδ : δ < κ) : ordinalSet δ ∈ V := v.transitive R.mem
    (mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal δ) ((size_ordinalSet δ).trans_lt hδ))
  have pos := D.posetIn v (carrier_mem v pw (sm hlt) (sm hlt) R.mem)
  apply Neighborhood.pattern.condition_of_generic v pos D.code_injective gen R.mem (sm (hl.trans hlt)) R.mem
  intro c _
  obtain ⟨B,i,h⟩ := (theorem_1_1_in_generic_extension v pw R hν hu hlt G gen hW).2 Λ hL hl c
  refine ⟨i,B,hW.symm ▸ trivial,fun S hS hs _ => ?_⟩
  simpa only [hW,Neighborhood.holds,stationaryOver_univ] using h S hS hs

/-- A condition in the generic filter forces the full coloring assertion of Theorem 1.2. -/
theorem theorem_1_2_forcing_condition (v : ZFCMinus V) (pw : HasPowerSet V) (R : RamseyIn V κ)
    (hν : ν.IsRegular) (hu : ℵ₀ < ν) (hlt : ν < κ) :
    let D := collapse v ν (aleph0_pos.trans_le hν.1) (ordinalSet ν) (ordinalSet κ)
    ∀ (G : Set D.Condition), GenericOver V D.code G → extension V D.code G = Set.univ →
      ∃ q ∈ G, Neighborhood.common.Forced V D.code κ ℵ₀ ℵ₀ q := by
  classical
  intro D G gen hW
  have sm {δ} (hδ : δ < κ) : ordinalSet δ ∈ V := v.transitive R.mem
    (mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal δ) ((size_ordinalSet δ).trans_lt hδ))
  have pos := D.posetIn v (carrier_mem v pw (sm hlt) (sm hlt) R.mem)
  apply Neighborhood.common.condition_of_generic v pos D.code_injective gen R.mem (sm (hu.trans hlt)) (sm (hu.trans hlt))
  intro c _
  let e : (ℵ₀ : Cardinal.{u}).ord.toType ≃ ℕ :=
    (Cardinal.eq.mp (show #(ℵ₀ : Cardinal.{u}).ord.toType = #(ULift.{u} ℕ) by simp)).some.trans Equiv.ulift
  obtain ⟨i,B,_,h⟩ := (theorem_1_2_in_generic_extension v pw R hν hu hlt G gen hW).2 (e ∘ c)
  refine ⟨e.symm i,B,hW.symm ▸ trivial,fun S hS hs _ => ?_⟩
  have fs := Cardinal.lt_aleph0_iff_set_finite.mp hs
  have hF := h fs.toFinset (by simpa only [fs.coe_toFinset] using hS)
  change StationaryOver _ {y ∈ B | ∀ x ∈ S, y ∈ neighbors c (e.symm i) x}
  rw [hW,stationaryOver_univ]
  simpa only [gamma,fs.mem_toFinset,neighbors,Function.comp_apply,e.apply_eq_iff_eq_symm_apply] using hF

end
end Levy
