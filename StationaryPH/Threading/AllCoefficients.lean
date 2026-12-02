import StationaryPH.Threading.ProjectedFamily
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Data.DFinsupp.Encodable

namespace Threading

open Set Cardinal
open scoped Cardinal DirectSum
universe u v

/-- The zero index denotes ℤ and the prime index p denotes ℤ/pℤ. -/
abbrev CyclicIndex := {n : ℕ // n = 0 ∨ n.Prime}
abbrev CyclicGroup (i : CyclicIndex) := ZMod i.val
abbrev Coefficients := ⨁ i : CyclicIndex, CyclicGroup i

theorem cyclic_nontrivial (i : CyclicIndex) : Nontrivial (CyclicGroup i) :=
  ZMod.nontrivial_iff.mpr (i.prop.elim (fun h he => Nat.zero_ne_one (h.symm.trans he)) Nat.Prime.ne_one)

theorem coefficients_countable : Countable Coefficients := by
  letI (i : CyclicIndex) : Countable (CyclicGroup i) := by
    change Countable (ZMod i.val)
    cases i.val with
    | zero => exact inferInstanceAs (Countable ℤ)
    | succ n => exact inferInstanceAs (Countable (Fin (n+1)))
  exact inferInstanceAs (Countable (Π₀ i : CyclicIndex, CyclicGroup i))

def coefficientProjection (i : CyclicIndex) : Coefficients →+ CyclicGroup i := DFinsupp.evalAddMonoidHom i

/-- Each nonzero abelian group contains ℤ or a cyclic group of prime order. -/
theorem cyclic_subgroup (B : Type v) [AddCommGroup B] [Nontrivial B] :
    ∃ (i : CyclicIndex) (f : CyclicGroup i →+ B), Function.Injective f := by
  classical
  obtain ⟨b,hb⟩ := exists_ne (0 : B)
  have select : ∃ (c : B) (i : CyclicIndex), addOrderOf c = i.val := by
    by_cases h : addOrderOf b = 0
    · exact ⟨b,⟨0,Or.inl rfl⟩,h⟩
    · obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (fun he => hb (AddMonoid.addOrderOf_eq_one_iff.mp he))
      exact ⟨(addOrderOf b / p) • b,⟨p,Or.inr hp⟩,addOrderOf_nsmul_addOrderOf_sub h hd⟩
  obtain ⟨c,i,hi⟩ := select
  let C := AddSubgroup.zmultiples c
  have cyc : IsAddCyclic C := by
    refine ⟨⟨⟨c,AddSubgroup.mem_zmultiples c⟩,fun z => ?_⟩⟩
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.1 z.prop
    exact ⟨k,Subtype.ext hk⟩
  have hcard : i.val = Nat.card C := hi.symm.trans (Nat.card_zmultiples c).symm
  let e := (ZMod.ringEquivCongr hcard).toAddEquiv.trans (zmodAddCyclicAddEquiv cyc)
  exact ⟨i,C.subtype.comp e.toAddMonoidHom,C.subtype_injective.comp e.injective⟩

/-- In the proof of Theorem 1.3, the projected families give a nontrivial two-family for
every nonzero abelian coefficient group, in any universe. -/
theorem nontrivial_all_coefficients {K : Type u} [LinearOrder K] (φ : Total K Coefficients)
    (hφ : TwoCoherent φ)
    (h : ∀ (i : CyclicIndex) (ψ : One (univ : Set K) (CyclicGroup i)), ¬Trivializes (mapTwo (coefficientProjection i) φ) ψ)
    (B : Type v) [AddCommGroup B] [Nontrivial B] :
    ∃ χ : Total K B, TwoCoherent χ ∧ ∀ ψ, ¬Trivializes χ ψ := by
  obtain ⟨i,f,hf⟩ := cyclic_subgroup B
  refine ⟨mapTwo f (mapTwo (coefficientProjection i) φ),(hφ.map _).map _,fun ψ hψ => ?_⟩
  obtain ⟨ψ',hψ'⟩ := triviality_of_map f hf _ ψ hψ
  exact h i ψ' hψ'

/-- The projection of the two-family to any cyclic summand has a dense set of violations. -/
theorem cyclic_projection_nontrivial {κ : Cardinal.{0}} (hκ : κ.IsRegular) (hu : ℵ₁ < κ) (i : CyclicIndex)
    (g : CoefficientName κ Coefficients (CyclicGroup i)) {p₀ : Approx κ.ord.toType Coefficients}
    (ht : ∀ p ≤ p₀, ∀ (a : κ.ord.toType) (x : Iio a), ∃ q ≤ p, ∃ c, g.Forces q ⟨a,x,c⟩) :
    ∀ p ≤ p₀, ∃ q ≤ p, q ∈ g.violations (coefficientProjection i) := by
  classical
  letI := cyclic_nontrivial i
  exact g.violations_dense (coefficientProjection i) (DirectSum.of CyclicGroup i) (fun _ => DFinsupp.single_eq_same) hκ hu ht

end Threading
