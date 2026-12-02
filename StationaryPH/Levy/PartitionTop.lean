import StationaryPH.Levy.PartitionForcing
import StationaryPH.Levy.Homogeneity

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {κ Λ μ ν : Cardinal.{u}} {l h : ZFSet.{u}}

/-- A formula with check parameters which holds in the collapse extension is forced at the top. -/
theorem Neighborhood.forced_top (d : Neighborhood) (v : ZFCMinus V) (hi : ℵ₀ ≤ ν)
    (hc : (collapse v ν (aleph0_pos.trans_le hi) l h).carrier ∈ V)
    (hk : ordinalSet κ ∈ V) (hl : ordinalSet Λ ∈ V) (hm : ordinalSet μ ∈ V) :
    let C := collapse v ν (aleph0_pos.trans_le hi) l h
    ∀ (G : Set C.Condition), GenericOver V C.code G →
      (∀ (H : Set C.Condition), GenericOver V C.code H → extension V C.code H = extension V C.code G →
        ∃ p ∈ H, d.Forced V C.code κ Λ μ p) → d.Forced V C.code κ Λ μ ⊤ := by
  intro C G gen hG
  let n := C.posetIn v hc
  let values : Fin 3 → V := ![⟨_,hk⟩,⟨_,hl⟩,⟨_,hm⟩]
  let a j := n.checkInternal v (values j)
  have ha (j) : (a j).1 = check (![ordinalSet κ,ordinalSet Λ,ordinalSet μ] j) := by fin_cases j <;> rfl
  refine ⟨a,ha,forces_of_dense _ _ _ _ _ ?_⟩
  intro q _
  obtain ⟨H,g,eq,hq⟩ := generic_through_condition v hi hc G gen q
  obtain ⟨p,hp,b,hb,hf⟩ := hG H g eq
  have eqn : b = a := funext fun j => Subtype.ext ((hb j).trans (ha j).symm)
  obtain ⟨r,_,hrq,hrp⟩ := g.dir _ hq _ hp
  exact ⟨r,hrq,forces_mono _ _ _ _ hrp (eqn ▸ hf)⟩

/-- The coloring assertion of Theorem 1.1 at the top condition of the collapse. -/
theorem theorem_1_1_forces (v : ZFCMinus V) (pw : HasPowerSet V) (R : WeaklyCompactIn V κ)
    (hn : ν.IsRegular) (hu : ℵ₀ < ν) (hlt : ν < κ) (hL : ℵ₀ ≤ Λ) (hl : Λ < ν) :
    let C := collapse v ν (aleph0_pos.trans_le hn.1) (ordinalSet ν) (ordinalSet κ)
    ∀ (G : Set C.Condition), GenericOver V C.code G → extension V C.code G = Set.univ →
      Neighborhood.pattern.Forced V C.code κ Λ κ ⊤ := by
  intro C G gen he
  have small {δ} (hd : δ < κ) : ordinalSet δ ∈ V := v.transitive R.mem
    (mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal δ) ((size_ordinalSet δ).trans_lt hd))
  have hc : C.carrier ∈ V := carrier_mem v pw (small hlt) (small hlt) R.mem
  apply Neighborhood.pattern.forced_top v hn.1 hc R.mem (small (hl.trans hlt)) R.mem G gen
  intro H g h
  exact theorem_1_1_forcing_condition v pw R hn hu hlt hL hl H g (h.trans he)

/-- The coloring assertion of Theorem 1.2 at the top condition of the collapse. -/
theorem theorem_1_2_forces (v : ZFCMinus V) (pw : HasPowerSet V) (R : RamseyIn V κ)
    (hn : ν.IsRegular) (hu : ℵ₀ < ν) (hlt : ν < κ) :
    let C := collapse v ν (aleph0_pos.trans_le hn.1) (ordinalSet ν) (ordinalSet κ)
    ∀ (G : Set C.Condition), GenericOver V C.code G → extension V C.code G = Set.univ →
      Neighborhood.common.Forced V C.code κ ℵ₀ ℵ₀ ⊤ := by
  intro C G gen he
  have small {δ} (hd : δ < κ) : ordinalSet δ ∈ V := v.transitive R.mem
    (mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal δ) ((size_ordinalSet δ).trans_lt hd))
  have hc : C.carrier ∈ V := carrier_mem v pw (small hlt) (small hlt) R.mem
  apply Neighborhood.common.forced_top v hn.1 hc R.mem (small (hu.trans hlt)) (small (hu.trans hlt)) G gen
  intro H g h
  exact theorem_1_2_forcing_condition v pw R hn hu hlt H g (h.trans he)

end
end Levy
