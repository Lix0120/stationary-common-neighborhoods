import StationaryPH.Iteration.SecondLift
import StationaryPH.Iteration.MasterClosure
import StationaryPH.Forcing.MasterEmbedding

namespace Threading.Material
open Set Cardinal FirstOrder Extraction Forcing Forcing.SetFormula Extraction.InternalSets
open scoped InitialSeg
universe u
noncomputable section
variable {M N : Set ZFSet.{u}} {κ : Cardinal.{u}} {A : Type u} [AddCommGroup A]
private abbrev K (κ : Cardinal.{u}) := κ.ord.toType

/-- Lemma 7.4 at the final master condition. The cone is countably closed, and the master forces the elementary lift. -/
theorem forced_second_lift [OrderBot (K κ)] [NoMaxOrder (K κ)] [Countable A] [Small.{u} N]
    (W : ZFCMinus M) (V : ZFCMinus N) (j : M ↪ₑ[setLanguage] N) (hu : ℵ₀ < κ) (hr : κ.IsRegular) (cl : ClosedOmega N)
    (o : Levy.ordinalSet κ ∈ M) (fixed : ∀ x ∈ Levy.ordinalSet κ, Elementary.map j x = x)
    (moved : Levy.ordinalSet κ ∈ (j ⟨_,o⟩).1) (c : A ↪ ZFSet.{u}) (coeff : ∀ a, c a ∈ Levy.ordinalSet κ)
    (d : ZFSet.range c ∈ M) (sub : groupSub c ∈ M)
    (r : ZFSet.range (Approx.code (entryCoding (K := K κ) c)) ∈ M)
    {G : Set (Approx (K κ) A)} (gen : GenericOver M (Approx.code (entryCoding c)) G)
    (high : ∀ a, ∃ p ∈ G, a ≤ p.height)
    {J : Type u} [LinearOrder J] [WellFoundedLT J] (e : K κ <i J)
    {T : Set (Thread (genericTwo G high))} (ht : ∀ a, ∃ t ∈ T, a ≤ t.height) (dir : DirectedOn (· ≥ ·) T)
    (rN : subsetCode (Approx.code (entryCoding c)) G ∈ N) (hN : subsetCode (lastCode e.orderIsoIio (entryCoding c)) T ∈ N) :
    ∃ (D : Levy.Poset.{u}) (_ : D.carrier = (j ⟨_,r⟩).1) (m : D.Condition),
      ClosedBelow (ℵ₁ : Cardinal.{u}) (univ : Set (Iic m)) ∧
      Nonempty (ForcedEmbedding (extension M (Approx.code (entryCoding c)) G) κ D.Condition m) := by
  let v := entryCoding (K := K κ) c
  let P := Approx.posetIn v W r
  obtain ⟨D,hd,m,f,hf,top,hm⟩ := master_below_image W V j hu o fixed moved c coeff d sub r gen high e ht dir rN hN
  let pD := D.posetIn V (hd.symm ▸ (j ⟨_,r⟩).2)
  have homega := (Elementary.map_val j W.infinity).symm.trans (fixed _ (Levy.omega_mem_ordinalSet hu))
  have kEq : kappaSet κ = Levy.ordinalSet κ := (range_eq_subsetCode (vertex κ)).symm
  have kM : kappaSet κ ∈ M := kEq.symm ▸ o
  refine ⟨D,hd,m,master_closed W V j hr hu c r D hd homega cl m,⟨?_⟩⟩
  apply ForcedEmbedding.ofMaster W V P pD (Approx.code_injective v) D.code_injective j (hd.symm.trans D.range_code.symm)
    (image_order W V j v r D hd) f hf (D.code_injective ((hf ⊤).symm.trans top)) gen m hm kM
  · intro i hi
    exact (Elementary.map_val j hi).symm.trans (fixed _ (ZFSet.mem_range.2 ⟨i,rfl⟩))
  · simpa only [kEq] using moved

end
end Threading.Material
