import StationaryPH.Levy.Lift
import StationaryPH.Levy.Hereditary
import StationaryPH.NormalUltrapower
import StationaryPH.Forcing.ElementaryChoice

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {ν κ : Cardinal.{u}} {M N : Set ZFSet.{u}}

/-- The von Neumann ordinal ω is in every uncountable initial ordinal. -/
theorem omega_mem_ordinalSet (hu : ℵ₀ < κ) : ZFSet.omega ∈ ordinalSet κ := by
  letI : WellFoundedLT (ULift.{u} ℕ) := ⟨InvImage.wf ULift.down Nat.lt_wfRel.wf⟩
  obtain ⟨e⟩ : Nonempty (PrincipalSeg ((· < ·) : ULift.{u} ℕ → _ → Prop) ((· < ·) : κ.ord.toType → _ → Prop)) :=
    Ordinal.type_lt_iff.mp (by rw [Ordinal.type_toType,Cardinal.lt_ord,Ordinal.card_type]; simpa using hu)
  have hm (n : ℕ) : natCode.{u} n ∈ ZFSet.omega := by
    induction n with
    | zero => exact ZFSet.omega_zero
    | succ n ih => exact ZFSet.omega_succ ih
  have eqn : ordinalValue e.top = ZFSet.omega := by
    rw [← range_ordinalValue_principal e]
    apply ZFSet.ext; intro z; rw [ZFSet.mem_range]
    constructor
    · rintro ⟨⟨n⟩,rfl⟩; rw [ordinalValue_nat]; exact hm n
    · induction z using Quotient.inductionOn with | _ b =>
        rintro ⟨⟨n⟩,hn⟩
        exact ⟨ULift.up n,(ordinalValue_nat n).trans (ZFSet.sound hn).symm⟩
  exact ZFSet.mem_range.2 ⟨e.top,eqn⟩

/-- The collapse embedding of Lemma 3.3 for the transitive normal ultrapower. -/
def ofUltrapower (modM : ZFCMinus M) [Small.{u} M] (hK : kappaSet κ ∈ M)
    (U : NormalMUltrafilter M (vertex κ)) (wf : WellFounded U.rel)
    (hν : ℵ₀ ≤ ν) (hlt : ν < κ)
    (hP : Embedding.ground (ν := ν) (κ := κ) ∈ M) :
    Embedding ν κ M (target (normalUltrapower modM hK U wf)) where
  source := modM
  target := by
    let J := normalEmbedding modM hK U wf
    have t : Transitive (target (normalUltrapower modM hK U wf)) := target_transitive (normalUltrapower modM hK U wf)
    have h := t (J ⟨_,hK⟩).2 (normalEmbedding_moved modM hK U wf)
    have hω := omega_mem_ordinalSet (hν.trans_lt hlt)
    change ZFSet.omega ∈ ZFSet.range (vertex κ) at hω
    rw [range_eq_subsetCode] at hω
    exact modM.ofElementary J t (t h hω)
  j := normalEmbedding modM hK U wf
  infinite := hν
  lt := hlt
  kappa_mem := by change ZFSet.range (vertex κ) ∈ M; rwa [range_eq_subsetCode]
  ground_mem := hP
  fixed := by
    intro x hx
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hx
    have hm := modM.transitive hK (mem_subsetCode.2 ⟨i,trivial,rfl⟩)
    exact (Elementary.map_val _ hm).trans (normalEmbedding_fixed modM hK U wf i hm)
  moved := by
    have aux (x : ZFSet.{u}) (he : kappaSet κ = x) : ∀ hx : x ∈ M, x ∈ (normalEmbedding modM hK U wf ⟨x,hx⟩).1 := by
      subst x; exact fun _ => normalEmbedding_moved modM hK U wf
    exact aux _ (range_eq_subsetCode (vertex κ)).symm _

/-- Lemma 3.3, (3.3) and (3.4), for an elementary embedding of critical point κ. -/
theorem lemma_3_3 (E : Embedding ν κ M N) (hk : κ.IsInaccessible) (hν : ν.IsRegular) :
    let P := E.cut.P
    let Q := E.cut.Q
    let R := E.cut.R
    let π := E.cut.iso
    P.carrier = Embedding.ground (ν := ν) (κ := κ) ∧ P.carrier ∈ N ∧
    P.carrier ∈ hereditarySets M κ.ord.toType ∧ P.carrier ∈ hereditarySets N κ.ord.toType ∧
    InternallyClosed N Q.code ν ∧ (E.j ⟨_,E.ground_mem⟩).1 = R.carrier ∧
    graph R.code (prodCode P.code Q.code ∘ π) ∈ N ∧
    (∀ p, (E.j ⟨P.code p,E.sourceP.conditions p⟩).1 = R.code (π.symm (p,⊤))) ∧
    ∀ (G : Set P.Condition) (H : Set Q.Condition), GenericOver M P.code G → GenericOver N P.code G →
      GenericOver (extension N P.code G) Q.code H →
      GenericOver N R.code (E.productFilter G H) ∧ Nonempty (GenericLift E.j P.code R.code G (E.productFilter G H)) := by
  dsimp only
  obtain ⟨hM,hN⟩ := E.hereditary_ground hk
  exact ⟨E.lower_eq_ground,E.lower_eq_ground.symm ▸ E.ground_mem_target,E.lower_eq_ground.symm ▸ hM,
    E.lower_eq_ground.symm ▸ hN,internallyClosed E.target hν _ _,E.image_ground,
    E.cut.iso_graph_mem (E.image_ground ▸ (E.j ⟨_,E.ground_mem⟩).2),E.image_condition,
    fun _ _ gM gN h => ⟨E.productGeneric gN h,⟨E.lift gM gN h⟩⟩⟩

end
end Levy
