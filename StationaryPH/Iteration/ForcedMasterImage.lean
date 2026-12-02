import StationaryPH.Iteration.RecoveredMaster
import StationaryPH.Iteration.ForcedFixedConditions

namespace Threading.Material
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {ν κ : Cardinal.{u}} {W M N : Set ZFSet.{u}} {A : Type u} [AddCommGroup A]

/-- Inside the forced target, the image of the carrier is defined by the two-coherence formula. -/
theorem forced_mem_carrier {Q : Type u} [Preorder Q] [OrderTop Q] {p : Q} (j : ForcedEmbedding W κ Q p)
    (c : A ↪ ZFSet.{u}) (o : Levy.ordinalSet κ ∈ W) (d : ZFSet.range c ∈ W) (sub : groupSub c ∈ W)
    (r : ZFSet.range (Approx.code (entryCoding (K := κ.ord.toType) c)) ∈ W) (s : j.T) {q : Q} (hq : q ≤ p) :
    s.1.ForcesMem (j.image ⟨_,r⟩).1 q ↔
    Holds j.T (conditionF (0 : Fin 6) 1 2 3 4 5)
      ![s,j.image ⟨_,o⟩,j.image ⟨_,d⟩,j.image ⟨_,sub⟩,j.image ⟨_,j.source.empty_mem⟩,j.image ⟨_,j.source.infinity⟩] q := by
  let ρ : Fin 6 → W := ![⟨_,o⟩,⟨_,d⟩,⟨_,sub⟩,⟨_,r⟩,⟨_,j.source.empty_mem⟩,⟨_,j.source.infinity⟩]
  let f : Fin 6 → (Fin 6 ⊕ Unit) := ![.inr (),.inl 0,.inl 1,.inl 2,.inl 4,.inl 5]
  let φ : Fml (Fin 6) := allSets fun l x => (isMem x (l 3)).iff
    ((conditionF (0 : Fin 6) 1 2 3 4 5).relabel ![x,l 0,l 1,l 2,l 4,l 5])
  have hφ : φ.Realize ρ := by
    rw [show φ = _ from rfl,realize_allSets]
    intro y
    rw [Language.Formula.realize_iff,realize_isMem,Language.Formula.realize_relabel,
      realize_conditionF j.source _ 0 1 2 3 4 5 rfl rfl]
    exact ZFSet.mem_range.trans (condition_iff c y.1).symm
  have H := j.elementary φ ρ hφ
  unfold φ at H
  exact (holds_iff_at ((holds_allSets _ _ _).1 H s) hq).trans
    ((holds_relabel (conditionF (0 : Fin 6) 1 2 3 4 5) f (addArg (j.image ∘ ρ) s) q).trans (by
      have e : addArg (j.image ∘ ρ) s ∘ f = ![s,j.image ⟨_,o⟩,j.image ⟨_,d⟩,j.image ⟨_,sub⟩,j.image ⟨_,j.source.empty_mem⟩,j.image ⟨_,j.source.infinity⟩] := by funext i; fin_cases i <;> rfl
      rw [e]))

/-- Every condition in r has image above the master in the reverse-inclusion order. -/
theorem forced_subset_master (E : Levy.Embedding ν κ M N) [OrderBot κ.ord.toType] [NoMaxOrder κ.ord.toType]
    (hu : ℵ₀ < κ) (c : A ↪ ZFSet.{u}) (hc : ∀ a, c a ∈ Levy.ordinalSet κ)
    {r : Set (Approx κ.ord.toType A)} (high : ∀ a, ∃ t ∈ r, a ≤ t.height) (dir : DirectedOn (· ≥ ·) r)
    (up : IsUpperSet r) (j : ForcedEmbedding W κ (AuxiliaryOrder E high) ⊤)
    (s : j.T) (eqs : s.1.ForcesEq (masterName E c high dir up) ⊤)
    (t : Approx κ.ord.toType A) (ht : t ∈ r) (mt : t.code (entryCoding c) ∈ W) :
    Holds j.T (isSubset (0 : Fin 2) 1) ![j.image ⟨_,mt⟩,s] ⊤ := by
  unfold isSubset allIn
  apply (holds_allSets _ _ _).2
  intro a q _ h
  have H := Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_mono (le_top (a := q))
    (forced_fixed_code j hu c hc t mt)) h
  apply Name.forcesMem_of_dense
  intro b hb
  obtain ⟨v,hv,x,hx,he⟩ := Name.dense_check_eq H b hb
  have hm := (forcesSubset_check_left _ _ _).1 (old_entry_mem_master E c high dir up t ht v) x hx
  exact ⟨v,hv,Name.forcesMem_congr (Name.forcesEq_symm he) (Name.forcesEq_symm (Name.forcesEq_mono le_top eqs)) hm⟩

end
end Threading.Material
