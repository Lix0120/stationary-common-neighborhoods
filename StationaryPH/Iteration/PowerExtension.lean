import StationaryPH.Iteration.MaterialPower
import StationaryPH.Iteration.OrdinalPower
import StationaryPH.Iteration.ThreadTriviality
import StationaryPH.Iteration.IntrinsicCollapse
import StationaryPH.Forcing.QuotientAmbient

namespace Threading.Material
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets Levy
universe u
noncomputable section
variable {κ : Cardinal.{u}} {M : Set ZFSet.{u}} {A : Type u} [AddCommGroup A]
private abbrev K (κ : Cardinal.{u}) := κ.ord.toType

/-- In the R-extension each nonempty short full-support product of threads is <κ-distributive. -/
theorem thread_power_distributive (hr : κ.IsRegular) (W : ZFCMinus M) (pw : HasPowerSet M)
    (hk : ordinalSet κ ∈ M) (C : GroupIn M A)
    (rc : ZFSet.range (Approx.code (entryCoding (K := K κ) C.code)) ∈ M)
    {G : Set (Approx (K κ) A)} (gr : GenericOver M (Approx.code (entryCoding C.code)) G)
    (ambient : extension M (Approx.code (entryCoding C.code)) G = Set.univ)
    {η : Ordinal.{u}} (pos : η ≠ 0) (hη : η < κ.ord) :
    let high := generic_heights W.transitive gr (heightSets_mem C.code W hk rc)
    Descent.Distributive κ (η.toType → Thread (genericTwo G high)) := by
  intro high
  letI := Cardinal.toTypeOrderBot (aleph0_pos.trans_le hr.1).ne'
  letI := Cardinal.noMaxOrder hr.1
  let w := Approx.code (entryCoding (K := K κ) C.code)
  let R := Approx.posetIn (entryCoding (K := K κ) C.code) W rc
  let J := OtherCoordinates pos
  have hJ : #J < κ := otherCoordinates_small pos hη
  obtain ⟨e⟩ : Nonempty ((#J).ord.toType ≃ J) := Cardinal.eq.1 (mk_ord_toType _)
  let i : J ↪ ZFSet.{u} := ⟨ordinalValue ∘ e.symm,ordinalValue_injective.comp e.symm.injective⟩
  have ei : ZFSet.range i = ordinalSet (#J) := by
    ext z; rw [ZFSet.mem_range,ordinalSet,ZFSet.mem_range]
    exact ⟨fun ⟨a,h⟩ => ⟨e.symm a,h⟩,fun ⟨a,h⟩ => ⟨e a,by simpa [i] using h⟩⟩
  have idx := ei.symm ▸ W.transitive hk (mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal (#J)) ((size_ordinalSet _).trans_lt hJ))
  let d := pairedCode (K := K κ) C.code
  have pairs : ZFSet.range d ∈ M := paired_range_mem C.code W hk C.carrier rc
  have all (f : J → Paired (K κ) A) : graph i (d ∘ f) ∈ M := by
    let g (j : (#J).ord.toType) := d (f (e j))
    have ag := R.sequence_mem_of_distributive W (Approx.code_injective _) gr (Approx.distributive hr) hk (#J).ord
      (ord_lt_ord.2 hJ) g (ZFSet.range d) pairs (fun j => ZFSet.mem_range.2 ⟨_,rfl⟩) (ambient.symm ▸ trivial)
    have eg : graph i (d ∘ f) = graph ordinalValue g := by
      ext z; rw [graph,graph,ZFSet.mem_range,ZFSet.mem_range]
      exact ⟨fun ⟨x,h⟩ => ⟨e.symm x,by simpa only [g,e.apply_symm_apply] using h⟩,
        fun ⟨x,h⟩ => ⟨e x,by simpa only [i,Function.Embedding.coeFn_mk,Function.comp_apply,e.symm_apply_apply,g] using h⟩⟩
    exact eg.symm ▸ ag
  let π := powerProjection κ A J
  let q := powerCode (K := K κ) C.code i
  have car : ZFSet.range q ∈ M := powerCode_carrier C.code i W pw idx pairs all
  have proj : graph q (w ∘ π.map) ∈ M := by
    have H := W.termImage_mem car ((Term.input (W := M) (v := q)).pair Term.input.first.first)
    simpa only [q,powerCode,pairedCode,firstCoord_pair,graph,π,powerProjection,w,Function.comp_apply] using H
  have dist := π.quotient_distributive (threadsAtHeight_distributive hr hJ) R W
    (powerCode_poset C.code i W idx pairs car) (powerCode_injective C.code i) (Approx.code_injective _) proj hk gr ambient
  let o := ordinalPowerIso pos (Thread (genericTwo G high))
  let f := (powerOverEmbedding (J := J) high gr.dir gr.up).trans o.toOrderEmbedding
  apply (Descent.distributive_iff_of_dense_embedding f ?_).1 dist
  intro t
  obtain ⟨y,hy⟩ := powerOverEmbedding_dense hr hJ high gr.dir gr.up (o.symm t)
  exact ⟨y,(o.le_symm_apply).1 hy⟩

end
end Threading.Material
