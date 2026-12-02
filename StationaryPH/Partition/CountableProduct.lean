import StationaryPH.Partition.Tukey
import StationaryPH.Partition.Product
import StationaryPH.Stationary

namespace Partition
open Set Cardinal
universe u v w
variable {J : Type u} {P : J → Type v} [∀ j, Preorder (P j)] {Q : Type w} [Preorder Q]

/-- The product Tukey map of Corollary 8.6, given an upper bound for every J-family in Q. -/
theorem tukey_pi (bound : ∀ f : J → Q, ∃ b, ∀ j, f j ≤ b) (h : ∀ j, TukeyLE (P j) Q) :
    TukeyLE (∀ j, P j) Q := by
  choose g hg using h
  choose B hB using bound
  refine ⟨fun x => B (fun j => g j (x j)),fun q => ?_⟩
  choose b hb using fun j => hg j q
  exact ⟨b,fun x hx j => hb j _ ((hB (fun j => g j (x j)) j).trans hx)⟩

/-- The supremum of a countable family below a regular uncountable cardinal. -/
private theorem countable_bound {κ : Cardinal.{u}} (hr : κ.IsRegular) (hu : ℵ₀ < κ)
    (f : ℕ → κ.ord.toType) : ∃ b, ∀ j, f j ≤ b := by
  have hs : #(range f) < κ := (countable_range f).le_aleph0.trans_lt hu
  obtain ⟨a,ha⟩ := Extraction.exists_strict_bound hr hs
  let B := {b | ∀ j, f j ≤ b}
  have hb : B.Nonempty := ⟨a,fun j => (ha _ ⟨j,rfl⟩).le⟩
  exact ⟨wellFounded_lt.min B hb,wellFounded_lt.min_mem B hb⟩

/-- Corollary 8.6, the Tukey bound for the countable product. -/
theorem tukey_countable_product {P : ℕ → Type v} [∀ j, Preorder (P j)]
    {κ μ : Cardinal.{u}} (hκ : κ.IsRegular) (hμ : μ.IsRegular) (hu : ℵ₀ < κ) (hv : ℵ₀ < μ)
    (h : ∀ j, TukeyLE (P j) (κ.ord.toType × μ.ord.toType)) :
    TukeyLE (∀ j, P j) (κ.ord.toType × μ.ord.toType) := by
  apply tukey_pi _ h
  intro f
  obtain ⟨a,ha⟩ := countable_bound hκ hu (fun j => (f j).1)
  obtain ⟨b,hb⟩ := countable_bound hμ hv (fun j => (f j).2)
  exact ⟨(a,b),fun j => ⟨ha j,hb j⟩⟩

/-- The cardinality of the colors used in the proof of Corollary 8.4. -/
theorem card_pair_colorings {K : Type u} (hK : ℵ₀ ≤ #K) :
    #((Fin 2 → K) → ℕ) = 2 ^ #K := by
  have h₂ : #(Fin 2 → K) = #K := by
    rw [mk_arrow]
    simp only [lift_uzero,mk_fin,lift_natCast]
    exact power_nat_eq hK (by decide : 1 ≤ 2)
  rw [mk_arrow,h₂]
  simp only [mk_nat,lift_aleph0,lift_uzero]
  exact power_eq_two_power hK (nat_lt_aleph0 2).le hK

/-- The product partition hypothesis of Corollary 8.4 from the two coordinate hypotheses. -/
theorem ph_one_prod {K : Type u} [Preorder K] {L : Type v} [Preorder L]
    (hinf : ℵ₀ ≤ #K) (hK : PH K 1 ℕ) (hL : PH L 1 (Set K)) : PH (K × L) 1 ℕ := by
  have hc : #((Fin 2 → K) → ℕ) = #(Set K) := (card_pair_colorings hinf).trans mk_set.symm
  obtain ⟨e⟩ := Cardinal.eq.mp hc
  apply hK.prod
  intro c
  obtain ⟨F,hF,i,hi⟩ := hL (fun q => e (c q))
  exact ⟨F,hF,e.symm i,fun f => e.injective ((hi f).trans (e.apply_symm_apply i).symm)⟩


/-- The partition hypothesis on the directed product in the proof of Corollary 8.6. -/
theorem ph_countable_product {P : ℕ → Type v} [∀ j, Preorder (P j)] [∀ j, Nonempty (P j)]
    [∀ j, IsDirected (P j) (· ≤ ·)] {κ μ : Cardinal.{u}} (hκ : κ.IsRegular) (hμ : μ.IsRegular)
    (hu : ℵ₀ < κ) (hv : ℵ₀ < μ) (h : ∀ j, TukeyLE (P j) (κ.ord.toType × μ.ord.toType))
    {C : Type w} {n : ℕ} (hp : PH (κ.ord.toType × μ.ord.toType) n C) : PH (∀ j, P j) n C := by
  letI : Infinite κ.ord.toType := Cardinal.infinite_iff.mpr (by simpa using hu.le)
  letI : Infinite μ.ord.toType := Cardinal.infinite_iff.mpr (by simpa using hv.le)
  letI : IsDirected (∀ j, P j) (· ≤ ·) := ⟨fun x y => by
    choose z h₁ h₂ using fun j => directed_of (· ≤ ·) (x j) (y j)
    exact ⟨z,h₁,h₂⟩⟩
  exact ph_of_tukey (tukey_countable_product hκ hμ hu hv h) hp

end Partition
