import StationaryPH.Iteration.IntrinsicEmbedding
import StationaryPH.Iteration.FinalPattern
import StationaryPH.Iteration.CechExtension

namespace Threading.Material
open Set Cardinal FirstOrder Extraction Extraction.InternalSets Forcing Forcing.SetFormula Levy Coherence
universe u v
noncomputable section
variable {ν κ : Cardinal.{u}} {V : Set ZFSet.{u}} {A : Type u} [AddCommGroup A] [Countable A]

open private Threading.Material.collapse_facts Threading.Material.aleph_two_regular Threading.Material.countable_group from StationaryPH.Iteration.CechExtension

abbrev CountableStationaryPattern (κ : Cardinal.{u}) :=
  ∀ k : PairColoring κ.ord.toType ℕ, ∃ (B : Set κ.ord.toType) (i : ℕ), StationaryPattern (κ := κ) k i B

/-- The countable stationary pattern in the Lévy and approximation extensions. -/
theorem pattern_after_collapse (v : ZFCMinus V) (pw : HasPowerSet V) (R : WeaklyCompactIn V κ)
    (hn : ν.IsRegular) (hu : ℵ₀ < ν) (hlt : ν < κ) (c : ULift.{u} Coefficients ↪ ZFSet.{u}) (hc : ∀ b, c b ∈ ordinalSet κ)
    (coeff : ZFSet.range c ∈ V) (subV : groupSub c ∈ V) :
    InApproximationExtension v hn κ c (CountableStationaryPattern κ) := by
  unfold InApproximationExtension
  intro D G gen V₁ w w' r gr ambient k
  letI : Countable Coefficients := coefficients_countable
  have reg : κ.IsRegular := Eq.subst (motive := Cardinal.IsRegular) (Threading.Material.collapse_facts v pw hn hlt R.mem G gen).2.2.2.symm (isRegular_succ hn.1)
  let A₀ := intrinsic_collapse_embedding v pw R hn hu hlt c hc coeff subV G gen r gr ambient
  exact countable_pattern_of_embeddings reg (hu.trans hlt) (fun x hx =>
    (A₀ x hx).elim fun W h => ⟨W,h.1,h.2.2.1,h.2.2.2.2⟩) k

/-- Theorem 1.3 in the same two-step generic extension, for a presentation of the coefficient group in the ground. -/
theorem theorem_1_3_in_generic_extension (v : ZFCMinus V) (pw : HasPowerSet V) (R : WeaklyCompactIn V κ)
    (hlt : ℵ_ 2 < κ) (c : ULift.{u} Coefficients ↪ ZFSet.{u}) (hc : ∀ b, c b ∈ ordinalSet κ)
    (coeff : ZFSet.range c ∈ V) (subV : groupSub c ∈ V) :
    InApproximationExtension v (ν := ℵ_ 2) Threading.Material.aleph_two_regular κ c
      (κ = ℵ_ 3 ∧ (∀ k : PairColoring (ℵ_ 3 : Cardinal.{u}).ord.toType ℕ,
        ∃ (X : Set (ℵ_ 3 : Cardinal.{u}).ord.toType) (i : ℕ), StationaryPattern k i X) ∧
        ∀ (B : Type v) [AddCommGroup B] [Nontrivial B], Nontrivial (CoverCech.ordinalCohomology (ℵ_ 3 : Cardinal.{u}).ord B 2)) := by
  unfold InApproximationExtension
  intro D G gen V₁ w w' r gr ambient
  letI : Countable Coefficients := coefficients_countable
  have ntr := cech_two_aleph_three v pw hlt R.mem c coeff subV ℤ G gen r gr ambient
  have hu : (ℵ₀ : Cardinal.{u}) < ℵ_ 2 := aleph0_lt_aleph_one.trans_le (aleph_le_aleph.2 (show (1 : Ordinal.{u}) ≤ 2 by norm_num))
  have H := pattern_after_collapse v pw R Threading.Material.aleph_two_regular hu hlt c hc coeff subV G gen r gr ambient
  refine ⟨ntr.1,ntr.1 ▸ H,fun B _ _ => (cech_two_aleph_three v pw hlt R.mem c coeff subV B G gen r gr ambient).2⟩

/-- A ground closed under countable sequences contains a coefficient presentation for Theorem 1.3. -/
theorem theorem_1_3_of_closedOmega (v : ZFCMinus V) (pw : HasPowerSet V) (R : WeaklyCompactIn V κ)
    (closed : ClosedOmega V) (hlt : ℵ_ 2 < κ) :
    ∃ c : ULift.{u} Coefficients ↪ ZFSet.{u}, ZFSet.range c ∈ V ∧ groupSub c ∈ V ∧
      InApproximationExtension v (ν := ℵ_ 2) Threading.Material.aleph_two_regular κ c
        (κ = ℵ_ 3 ∧ (∀ k : PairColoring (ℵ_ 3 : Cardinal.{u}).ord.toType ℕ,
          ∃ (X : Set (ℵ_ 3 : Cardinal.{u}).ord.toType) (i : ℕ), StationaryPattern k i X) ∧
          ∀ (B : Type v) [AddCommGroup B] [Nontrivial B], Nontrivial (CoverCech.ordinalCohomology (ℵ_ 3 : Cardinal.{u}).ord B 2)) := by
  letI : Countable Coefficients := coefficients_countable
  have hlt' : ℵ₁ < κ := (aleph_le_aleph.2 (show (1 : Ordinal.{u}) ≤ 2 by norm_num)).trans_lt hlt
  have mem := mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal ℵ₁) ((size_ordinalSet ℵ₁).trans_lt hlt')
  have home := v.transitive R.mem mem
  have seq := closedSequences_alephOne v hlt'.le R.mem closed
  have nn : NoNewSequences V ℵ₁ := fun δ hd f a ha hf => seq δ hd f (fun i => v.transitive ha (hf i))
  obtain ⟨b,hb⟩ := Threading.Material.countable_group v aleph0_lt_aleph_one nn home (ULift.{u} Coefficients)
  exact ⟨b.code,b.carrier,b.sub,theorem_1_3_in_generic_extension v pw R hlt b.code
    (fun x => (ordinalSet_isOrdinal κ).mem_trans (hb x) mem) b.carrier b.sub⟩

end
end Threading.Material
