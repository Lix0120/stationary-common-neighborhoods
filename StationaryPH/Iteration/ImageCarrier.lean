import StationaryPH.Iteration.Carrier
import StationaryPH.Levy.Theorem
import Mathlib.Order.Interval.Set.InitialSeg

namespace Threading.Material
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
open scoped InitialSeg
universe u
noncomputable section
variable {K J A : Type u} [LinearOrder K] [WellFoundedLT K] [LinearOrder J] [WellFoundedLT J] [AddCommGroup A]
variable (c : A ↪ ZFSet.{u}) {M N : Set ZFSet.{u}}

private def definesCarrier {α : Type} (o d sub r empty ω : α) : Fml α :=
  allSets fun i z => (isMem z (i r)).iff (conditionF z (i o) (i d) (i sub) (i empty) (i ω))

private theorem realize_definesCarrier (W : ZFCMinus M) {α : Type} (ρ : α → M) (o d sub r empty ω : α)
    (he : (ρ empty).1 = ∅) (hω : (ρ ω).1 = ZFSet.omega) :
    (definesCarrier o d sub r empty ω).Realize ρ ↔
      ∀ z : M, z.1 ∈ (ρ r).1 ↔ Condition z.1 (ρ o).1 (ρ d).1 (ρ sub).1 := by
  rw [definesCarrier,realize_allSets]
  apply forall_congr'; intro z
  rw [Language.Formula.realize_iff,realize_isMem,realize_conditionF W (extend ρ z) (.inr ()) (.inl o) (.inl d) (.inl sub) (.inl empty) (.inl ω) he hω]; rfl

/-- Elementarity identifies j(R) with the coherent conditions computed in the target model. -/
theorem mem_image_carrier (W : ZFCMinus M) (V : ZFCMinus N) (j : M ↪ₑ[setLanguage] N)
    (o : ZFSet.range (ordinalValue (K := K)) ∈ M) (d : ZFSet.range c ∈ M) (sub : groupSub c ∈ M)
    (r : ZFSet.range (Approx.code (entryCoding (K := K) c)) ∈ M)
    (h0 : (j ⟨_,W.empty_mem⟩).1 = ∅) (hω : (j ⟨_,W.infinity⟩).1 = ZFSet.omega) (z : N) :
    z.1 ∈ (j ⟨_,r⟩).1 ↔ Condition z.1 (j ⟨_,o⟩).1 (j ⟨_,d⟩).1 (j ⟨_,sub⟩).1 := by
  let ρ : Fin 6 → M := ![⟨_,o⟩,⟨_,d⟩,⟨_,sub⟩,⟨_,r⟩,⟨_,W.empty_mem⟩,⟨_,W.infinity⟩]
  have H := (realize_definesCarrier W ρ 0 1 2 3 4 5 rfl rfl).2 (fun p => ZFSet.mem_range.trans (condition_iff c p.1).symm)
  exact (realize_definesCarrier V (j ∘ ρ) 0 1 2 3 4 5 h0 hω).1 ((j.map_formula _ ρ).2 H) z

/-- A principal initial segment preserves all the entries of an old approximation. -/
theorem oldCode_eq (e : K <i J) (p : Approx K A) : oldCode e.orderIsoIio (entryCoding c) p = p.code (entryCoding c) := by
  apply ZFSet.ext; intro z; rw [oldCode,Approx.code,mem_subsetCode,mem_subsetCode]
  apply exists_congr; intro i
  apply and_congr_right'; cases i with
  | inl a =>
    change mark (ordinalValue (e a)) = z ↔ mark (ordinalValue a) = z
    rw [ordinalValue_principal e]
  | inr t =>
    change tag (ordinalValue (e t.a)) (ordinalValue (e t.b)) (ordinalValue (e t.x.1)) (c t.value) = z ↔ _
    simp only [ordinalValue_principal e]; rfl

/-- The material master is a condition of j(R), with height the image-cut ordinal. -/
theorem master_in_image [NoMaxOrder K] (W : ZFCMinus M) (V : ZFCMinus N) (j : M ↪ₑ[setLanguage] N)
    (o : ZFSet.range (ordinalValue (K := K)) ∈ M) (d : ZFSet.range c ∈ M) (sub : groupSub c ∈ M)
    (r : ZFSet.range (Approx.code (entryCoding (K := K) c)) ∈ M)
    (h0 : (j ⟨_,W.empty_mem⟩).1 = ∅) (hω : (j ⟨_,W.infinity⟩).1 = ZFSet.omega)
    (hd : (j ⟨_,d⟩).1 = ZFSet.range c) (hsub : (j ⟨_,sub⟩).1 = groupSub c)
    (moved : ZFSet.range (ordinalValue (K := K)) ∈ (j ⟨_,o⟩).1)
    (e : K <i J) {G : Set (Approx K A)} (high : ∀ a, ∃ p ∈ G, a ≤ p.height) (dir : DirectedOn (· ≥ ·) G)
    {H : Set (Thread (genericTwo G high))} (ht : ∀ a, ∃ t ∈ H, a ≤ t.height) (dirT : DirectedOn (· ≥ ·) H)
    (rN : subsetCode (Approx.code (entryCoding c)) G ∈ N) (hN : subsetCode (lastCode e.orderIsoIio (entryCoding c)) H ∈ N) :
    ∃ (m : Approx J A), m.height = e.top ∧ m.code (entryCoding c) ∈ (j ⟨_,r⟩).1 ∧
      ∀ p ∈ G, p.code (entryCoding c) ⊆ m.code (entryCoding c) := by
  have hG : subsetCode (oldCode e.orderIsoIio (entryCoding c)) G ∈ N := by
    simpa only [funext (oldCode_eq c e)] using rN
  obtain ⟨m,hm,hM,le⟩ := material_master_mem e.orderIsoIio (entryCoding c) high dir ht dirT V hG hN
  have ho : (j ⟨_,o⟩).1.IsTransitive := by
    let ρ : Unit → M := fun _ => ⟨_,o⟩
    have hi : (ρ ()).1.IsTransitive := ((range_eq_subsetCode _) ▸ carrier_isOrdinal).isTransitive
    exact (realize_transitiveF V.transitive (j ∘ ρ) ()).1
      ((j.map_formula _ ρ).2 ((realize_transitiveF W.transitive ρ ()).2 hi))
  refine ⟨m,hm,(mem_image_carrier c W V j o d sub r h0 hω ⟨_,hM⟩).2 ?_,fun p hp => (oldCode_eq c e p) ▸ le p hp⟩
  rw [hd,hsub]
  exact condition_code_at c m _ ho (by change ordinalValue m.height ∈ _; rw [hm,← range_ordinalValue_principal e]; exact moved)

end
end Threading.Material
