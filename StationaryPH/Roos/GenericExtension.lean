import StationaryPH.Roos.Derived
import StationaryPH.Levy.ProductExtension

namespace Levy
open Set Cardinal Forcing Forcing.SetFormula Partition Roos
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {ν κ μ Λ : Cardinal.{u}}

/-- Corollary 8.6. The map (8.2) in the generic extension of Corollary 8.4. -/
theorem corollary_8_6 (v : ZFCMinus V) (pw : HasPowerSet V) (R : WeaklyCompactIn V κ)
    (S : WeaklyCompactIn V Λ) (hn : ν.IsRegular) (hm : μ.IsRegular) (hu : ℵ₀ < ν)
    (hnk : ν < κ) (hkm : κ < μ) (hml : μ < Λ) (hpow : size (powerIn V (ordinalSet κ)) < μ) :
    let D := collapse v ν (aleph0_pos.trans_le hn.1) (ordinalSet ν) (ordinalSet κ)
    ∀ (G : Set D.Condition) (g : GenericOver V D.code G),
      let W := extension V D.code G
      let wm := collapseExtensionModel v pw hn.1 hnk R.mem G g
      let E := collapse wm μ (aleph0_pos.trans_le hm.1) (ordinalSet μ) (ordinalSet Λ)
      ∀ (H : Set E.Condition), GenericOver W E.code H → extension W E.code H = Set.univ →
        ∀ (P : ℕ → Type u) [∀ j, Preorder (P j)] [∀ j, Nonempty (P j)]
          [∀ j, IsDirected (P j) (· ≤ ·)] (A : ∀ j, System.{u,u} (P j)),
          (∀ j, TukeyLE (P j) ((Order.succ ν).ord.toType × (Order.succ μ).ord.toType)) →
            Function.Bijective (sumLimOne A) := by
  intro D G g W wm E H gen hU P _ _ _ A ht
  obtain ⟨_,_,_,ph⟩ := corollary_8_4 v pw R S hn hm hu hnk hkm hml hpow G g H gen hU
  have h₁ := isRegular_succ hn.1
  have h₂ := isRegular_succ hm.1
  have u₁ := hu.trans (Order.lt_succ ν)
  have u₂ := (hu.trans (hnk.trans hkm)).trans (Order.lt_succ μ)
  letI : Infinite (Order.succ ν).ord.toType := Cardinal.infinite_iff.mpr (by simpa using u₁.le)
  letI : Infinite (Order.succ μ).ord.toType := Cardinal.infinite_iff.mpr (by simpa using u₂.le)
  exact Roos.corollary_8_6 A h₁ h₂ u₁ u₂ ht (ph _ ⟨id,fun q => ⟨q,fun _ h => h⟩⟩)

end
end Levy
