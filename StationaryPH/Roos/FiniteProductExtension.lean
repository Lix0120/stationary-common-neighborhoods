import StationaryPH.Levy.FiniteProductExtension
import StationaryPH.Roos.GenericExtension

namespace Levy
open Set Cardinal Forcing Forcing.SetFormula Partition Roos
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {κ Λ : Cardinal.{u}}

/-- Equation (8.2) for the finite aleph indices in the last assertion of Corollary 8.4. -/
theorem corollary_8_6_aleph (a b : ℕ) (ha : 2 ≤ a) (hb : a+3 ≤ b)
    (v : ZFCMinus V) (pw : HasPowerSet V) (R : WeaklyCompactIn V κ) (S : WeaklyCompactIn V Λ)
    (hnk : ℵ_ ((a-1 : ℕ) : Ordinal.{u}) < κ) (hδ : Order.succ κ < Λ) (hml : ℵ_ ((b-1 : ℕ) : Ordinal.{u}) < Λ) :
    InPreparedExtension (Λ := Λ) v pw R.mem (ordinal_mem_below v S.mem hδ)
      (aleph0_le_aleph ((a-1 : ℕ) : Ordinal.{u})) (aleph0_le_aleph ((b-1 : ℕ) : Ordinal.{u})) hnk
      (∀ (P : ℕ → Type u) [∀ j, Preorder (P j)] [∀ j, Nonempty (P j)] [∀ j, IsDirected (P j) (· ≤ ·)]
        (A : ∀ j, System.{u,u} (P j)), (∀ j, TukeyLE (P j) ((ℵ_ (a : Ordinal.{u})).ord.toType × (ℵ_ (b : Ordinal.{u})).ord.toType)) →
          Function.Bijective (sumLimOne A)) := by
  refine InPreparedExtension.mono (ν := ℵ_ ((a-1 : ℕ) : Ordinal.{u})) (μ := ℵ_ ((b-1 : ℕ) : Ordinal.{u}))
    (Λ := Λ) (corollary_8_4_aleph a b ha hb v pw R S hnk hδ hml) ?_
  rintro ⟨_,_,_,ph⟩ P _ _ _ A ht
  have u₁ : ℵ₀ < ℵ_ (a : Ordinal.{u}) := by rw [← aleph_zero]; apply aleph_lt_aleph.2; exact_mod_cast (show 0 < a by omega)
  have u₂ : ℵ₀ < ℵ_ (b : Ordinal.{u}) := by rw [← aleph_zero]; apply aleph_lt_aleph.2; exact_mod_cast (show 0 < b by omega)
  letI (o : Ordinal.{u}) : Infinite (ℵ_ o).ord.toType := Cardinal.infinite_iff.mpr (by simpa using aleph0_le_aleph o)
  exact Roos.corollary_8_6 A (aleph_nat_regular a) (aleph_nat_regular b) u₁ u₂ ht (ph _ ⟨id,fun q => ⟨q,fun _ h => h⟩⟩)

end
end Levy
