import StationaryPH.Iteration.GenericTrivializer
import StationaryPH.Iteration.ApproximationName
import StationaryPH.Iteration.ViolationRows
import StationaryPH.Iteration.PairedInModel

namespace Threading.Material
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section

/-- In M[G] the generic two-coherent family is nontrivial. In M[G][T] the union of the
generic threads is a trivializer of the same family. Both families have their ordinal-position codes. -/
theorem generic_nontrivial_then_trivial {κ : Cardinal.{u}} {M : Set ZFSet.{u}}
    {A : Type u} [AddCommGroup A] [Nontrivial A] (hr : κ.IsRegular) (hu : ℵ₁ < κ)
    (W : ZFCMinus M) (pw : Levy.HasPowerSet M) (hk : Levy.ordinalSet κ ∈ M) (C : GroupIn M A)
    (rc : ZFSet.range (Approx.code (entryCoding (K := κ.ord.toType) C.code)) ∈ M)
    {G : Set (Approx κ.ord.toType A)} (gr : GenericOver M (Approx.code (entryCoding C.code)) G) :
    let w := Approx.code (entryCoding (K := κ.ord.toType) C.code)
    let V := extension M w G
    let high := generic_heights W.transitive gr (heightSets_mem C.code W hk rc)
    let Φ := genericTwo G high
    let v := positionCode (ordinalPosition (K := κ.ord.toType)) C.code
    TwoCoherent Φ ∧ subsetCode v.two (twoGraph Φ) ∈ V ∧
      (∀ ψ, subsetCode v.one (oneGraph ψ) ∈ V → ¬ Trivializes Φ ψ) ∧
      ∀ T : Set (Thread Φ), GenericOver V (threadCode C.code high gr.dir gr.up) T →
        ∃ ψ, Trivializes Φ ψ ∧ subsetCode v.one (oneGraph ψ) ∈ extension V (threadCode C.code high gr.dir gr.up) T := by
  letI := Cardinal.toTypeOrderBot (aleph0_pos.trans_le hr.1).ne'
  letI := Cardinal.noMaxOrder hr.1
  intro w V high Φ v
  let R := Approx.posetIn _ W rc
  have hgt := heightSets_mem C.code W hk rc
  let π := AddMonoidHom.id A
  have id_mem : graph C.code (C.code ∘ π) ∈ M := W.termImage_mem C.carrier (.pair .input .input)
  have H := generic_projection hr hu π π (fun _ => rfl) v W R (Approx.code_injective _) gr hgt
    (position_coordinates_mem W hk C.code C.carrier) (violation_rows_mem W pw hk C)
    (approximation_relation_mem W hk C.code C.code C.carrier rc π id_mem)
  refine ⟨H.1,H.2.1,H.2.2,?_⟩
  intro T gt
  have Z := R.extension_zfc W (Approx.code_injective _) gr
  have incl : M ⊆ V := ground_subset_extension W (R.conditions ⊤) (gr.top_mem R)
  have hm := paired_range_mem C.code W hk C.carrier rc
  have D : PosetIn M (pairedCode (K := κ.ord.toType) C.code) :=
    ⟨fun p => W.transitive hm (ZFSet.mem_range.2 ⟨p,rfl⟩),hm,paired_order_mem C.code W hm⟩
  have tp := thread_poset C.code high gr.dir gr.up Z (D.of_subset incl) (gr.code_mem_extension W R)
  exact generic_trivializer C.code high gr.dir gr.up Z (incl hk)
    (incl (W.transitive C.carrier (ZFSet.mem_range.2 ⟨0,rfl⟩))) (incl C.sub) tp gt

end
end Threading.Material
