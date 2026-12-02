import StationaryPH.Iteration.CyclicFamily
import StationaryPH.Iteration.Theorem13

namespace Threading.GroupIn
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets Levy
universe u
noncomputable section
variable {V : Set ZFSet.{u}}

private def composeEquiv {A B : Type u} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) (g : GroupIn V B) : GroupIn V A where
  code := e.toEquiv.toEmbedding.trans g.code
  carrier := by
    have h : ZFSet.range (g.code ∘ e) = ZFSet.range g.code := by
      ext z; rw [ZFSet.mem_range,ZFSet.mem_range]
      exact ⟨fun ⟨x,h⟩ => ⟨e x,h⟩,fun ⟨b,h⟩ => ⟨e.symm b,by simpa only [Function.comp_apply,e.apply_symm_apply] using h⟩⟩
    exact h.symm ▸ g.carrier
  sub := by
    let d := g.code ∘ e
    have h : graph (prodCode d d) (fun t : A × A => d (t.1-t.2)) = graph (prodCode g.code g.code) (fun t : B × B => g.code (t.1-t.2)) := by
      ext z; rw [graph,graph,ZFSet.mem_range,ZFSet.mem_range]
      constructor
      · rintro ⟨⟨a,b⟩,rfl⟩
        exact ⟨(e a,e b),congrArg (ZFSet.pair _) (congrArg g.code (map_sub e a b).symm)⟩
      · rintro ⟨⟨a,b⟩,rfl⟩
        exact ⟨(e.symm a,e.symm b),by simp [prodCode,d]⟩
    exact h.symm ▸ g.sub

private def reindex : Coefficients ≃+ Π₀ i : Cyclic.Index.{u}, CyclicGroup i.down where
  toEquiv := DFinsupp.equivCongrLeft (β := CyclicGroup) Equiv.ulift.symm
  map_add' := fun _ _ => by ext; rfl

/-- A material presentation of the coefficient group of §7 over a transitive ground. -/
theorem coefficients_mem (W : ZFCMinus V) (pw : HasPowerSet V) :
    Nonempty (GroupIn V (ULift.{u} Coefficients)) := by
  obtain ⟨g⟩ := Cyclic.directSum_mem W pw
  let e := DFinsupp.mapRange.addEquiv (fun i : Cyclic.Index.{u} => (AddEquiv.ulift (α := CyclicGroup i.down)).symm)
  exact ⟨composeEquiv ((AddEquiv.ulift.trans reindex).trans e) g⟩

end
end Threading.GroupIn

namespace Threading.Material
open Set Cardinal Forcing Forcing.SetFormula Extraction Extraction.InternalSets Levy Coherence
universe u v
noncomputable section
open private Threading.Material.aleph_two_regular from StationaryPH.Iteration.CechExtension

/-- Theorem 1.3 in the two-step generic extension of a ground with a weakly compact cardinal. -/
theorem theorem_1_3 {V : Set ZFSet.{u}} {κ : Cardinal.{u}} (v : ZFCMinus V) (pw : HasPowerSet V)
    (R : WeaklyCompactIn V κ) (hlt : ℵ_ 2 < κ) :
    ∃ c : ULift.{u} Coefficients ↪ ZFSet.{u}, ZFSet.range c ∈ V ∧ groupSub c ∈ V ∧
      InApproximationExtension v (ν := ℵ_ 2) Threading.Material.aleph_two_regular κ c
        (κ = ℵ_ 3 ∧ (∀ k : PairColoring (ℵ_ 3 : Cardinal.{u}).ord.toType ℕ,
          ∃ (X : Set (ℵ_ 3 : Cardinal.{u}).ord.toType) (i : ℕ), StationaryPattern k i X) ∧
          ∀ (B : Type v) [AddCommGroup B] [Nontrivial B], Nontrivial (CoverCech.ordinalCohomology (ℵ_ 3 : Cardinal.{u}).ord B 2)) := by
  letI : Countable Coefficients := coefficients_countable
  obtain ⟨g⟩ := GroupIn.coefficients_mem v pw
  have h₀ : ℵ₀ < κ := aleph0_lt_aleph_one.trans ((aleph_le_aleph.2 (show (1 : Ordinal.{u}) ≤ 2 by norm_num)).trans_lt hlt)
  obtain ⟨c,hc,coeff,sub⟩ := g.ordinal_presentation v (mk_le_aleph0.trans_lt h₀)
  exact ⟨c,coeff,sub,theorem_1_3_in_generic_extension v pw R hlt c hc coeff sub⟩

end
end Threading.Material
