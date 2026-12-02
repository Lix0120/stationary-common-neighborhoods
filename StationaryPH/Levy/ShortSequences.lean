import StationaryPH.Levy.Ground

namespace Levy
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {ν κ : Cardinal.{u}} {V : Set ZFSet.{u}}

/-- A sequence of length δ<ν with values below κ is a row of a single collapse condition. -/
theorem graph_mem_of_collapse (v : ZFCMinus V) (hk : κ.IsRegular) (hlt : ν < κ)
    (hP : Embedding.ground (ν := ν) (κ := κ) ∈ V) {δ : Ordinal.{u}} (hd : δ < ν.ord)
    (f : δ.toType → κ.ord.toType) : graph ordinalValue (vertex κ ∘ f) ∈ V := by
  have hn : ordinalSet ν ∈ ordinalSet κ := mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal ν)
    ((size_ordinalSet ν).trans_lt hlt)
  obtain ⟨n,hn'⟩ := ZFSet.mem_range.1 hn
  obtain ⟨a,ha⟩ := upperBound hk ((mk_toType δ).trans_lt ((lt_ord.1 hd).trans hlt)) f
  let b := max a n
  have hb : ordinalValue b ∉ ordinalSet ν := by
    rw [← hn']
    intro hx
    obtain ⟨j,hj,e⟩ := mem_ordinalValue_iff.1 hx
    have eq : j = b := ordinalValue_injective e
    exact (not_lt_of_ge (show n ≤ b from le_max_right _ _)) (eq ▸ hj)
  let step (i : δ.toType) := tag (ordinalValue b) (ordinalValue i) (vertex κ (f i))
  have hi (i : δ.toType) : ordinalValue i ∈ ordinalSet ν := by
    let e := Ordinal.principalSegToType hd
    exact ZFSet.mem_range.2 ⟨e i,ordinalValue_principal e i⟩
  have valid : Valid ν (ordinalSet ν) (ordinalSet κ) (ZFSet.range step) := by
    refine ⟨(card_range_le step).trans_lt ((mk_toType δ).trans_lt (lt_ord.1 hd)),?_,?_⟩
    · intro z hz
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hz
      exact ⟨_,ZFSet.mem_range.2 ⟨b,rfl⟩,hb,_,hi i,_,ordinalValue_mem_of_lt ((ha i).trans_le (le_max_left _ _)),rfl⟩
    · intro k x y hx hy
      obtain ⟨i,ei⟩ := ZFSet.mem_range.1 hx
      obtain ⟨j,ej⟩ := ZFSet.mem_range.1 hy
      obtain ⟨ki,xi⟩ := ZFSet.pair_inj.1 ei
      obtain ⟨kj,yj⟩ := ZFSet.pair_inj.1 ej
      have eq : i = j := ordinalValue_injective (ZFSet.pair_inj.1 (ki.trans kj.symm)).2
      subst j; exact xi.symm.trans yj
  have hs := v.transitive hP (mem_carrier.2 ⟨Set.mem_univ _,valid⟩)
  have h := v.termImage_mem hs (Term.pair (.second (.first .input)) (.second .input))
  simpa only [step,tag,firstCoord_pair,secondCoord_pair,graph,Function.comp_apply] using h

/-- Short sequences in a set enumerated in V by κ are in V when V contains the collapse. -/
theorem enumerated_sequence_mem (v : ZFCMinus V) (hk : κ.IsRegular) (hlt : ν < κ)
    (hP : Embedding.ground (ν := ν) (κ := κ) ∈ V) {a : ZFSet.{u}}
    (e : κ.ord.toType ≃ Shrink.{u} a.toSet) (he : graph (vertex κ) (groundElement a ∘ e) ∈ V)
    {δ : Ordinal.{u}} (hd : δ < ν.ord) (f : δ.toType → ZFSet.{u}) (hf : ∀ i, f i ∈ a) :
    graph ordinalValue f ∈ V := by
  let g (i : δ.toType) := e.symm (equivShrink _ ⟨f i,hf i⟩)
  have hg := graph_mem_of_collapse v hk hlt hP hd g
  let s := graph (vertex κ) (groundElement a ∘ e)
  have val (i : δ.toType) : valueAt s (vertex κ (g i)) = f i := by
    simpa only [Function.comp_apply,g,e.apply_symm_apply,groundElement,Equiv.symm_apply_apply] using
      valueAt_graph (f := groundElement a ∘ e) ordinalValue_injective (g i)
  have h := v.termImage_mem (v := fun i => ZFSet.pair (ordinalValue i) (vertex κ (g i))) hg
    (Term.pair (.first .input) (.app (.param he) (.second .input)))
  change ZFSet.range (fun i => ZFSet.pair (firstCoord (ZFSet.pair (ordinalValue i) (vertex κ (g i))))
    (valueAt s (secondCoord (ZFSet.pair (ordinalValue i) (vertex κ (g i)))))) ∈ V at h
  simpa only [firstCoord_pair,secondCoord_pair,val,graph] using h

end
end Levy
