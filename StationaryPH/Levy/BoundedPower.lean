import StationaryPH.Levy.BoundedNames
import StationaryPH.Levy.SmallPreservationValues

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {ν κ : Cardinal.{u}}

/-- The bounded subsets of κ in V. -/
def boundedPower (V : Set ZFSet.{u}) (κ : Cardinal.{u}) :=
  (powerIn V (ordinalSet κ)).sep (fun s => ∃ d ∈ ordinalSet κ, s ⊆ d)

@[simp] theorem mem_boundedPower {s : ZFSet.{u}} :
    s ∈ boundedPower V κ ↔ s ∈ V ∧ ∃ d ∈ ordinalSet κ, s ⊆ d := by
  rw [boundedPower,ZFSet.mem_sep,mem_powerIn]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun ⟨h,d,hd,sub⟩ =>
    ⟨⟨fun _ hz => (ordinalSet_isOrdinal κ).mem_trans (sub hz) hd,h⟩,d,hd,sub⟩⟩

theorem boundedPower_eq_smallPower (hk : κ.IsRegular) :
    boundedPower V κ = smallPower V κ (ordinalSet κ) := by
  apply ZFSet.ext; intro s; rw [mem_boundedPower,mem_smallPower]
  constructor
  · rintro ⟨h,d,hd,sub⟩
    exact ⟨⟨fun _ hz => (ordinalSet_isOrdinal κ).mem_trans (sub hz) hd,h⟩,(size_mono sub).trans_lt (size_lt_of_mem hd)⟩
  · rintro ⟨⟨sub,hm⟩,hs⟩
    have h (i : Shrink.{u} s.toSet) : ∃ j : κ.ord.toType, vertex κ j = groundElement s i :=
      ZFSet.mem_range.1 (sub ((equivShrink _).symm i).2)
    choose j hj using h
    obtain ⟨b,hb⟩ := upperBound hk hs j
    refine ⟨hm,vertex κ b,ZFSet.mem_range.2 ⟨b,rfl⟩,?_⟩
    intro x hx
    let i := equivShrink s.toSet ⟨x,hx⟩
    have he : vertex κ (j i) = x := (hj i).trans (by simp [i,groundElement])
    exact he ▸ ordinalValue_mem_of_lt (hb i)

theorem boundedPower_mem (v : ZFCMinus V) (pw : HasPowerSet V) (kV : ordinalSet κ ∈ V) :
    boundedPower V κ ∈ V := by
  let φ : Fml (Unit ⊕ Unit) := exIn (.inr ()) fun j d => isSubset (j (.inl ())) d
  apply v.sep_mem v.transitive φ (fun _ => ⟨_,kV⟩) (pw _ kV)
  intro x _
  simp only [φ,realize_exIn v.transitive,realize_isSubset v.transitive,extend,Sum.elim_inl,Sum.elim_inr,exists_prop]

private theorem boundedPower_hereditary_groundPoset (v : ZFCMinus V) (pw : HasPowerSet V)
    (H : StrongLimitIn V κ) (hk : κ.IsRegular) (hn : ν.IsRegular) (hlt : ν < κ) (kV : ordinalSet κ ∈ V)
    (seq : HasOrdinalSequences V ν κ) :
    let D := groundPoset ν κ hn.1
    ∀ (G : Set D.Condition), GenericOver V D.code G →
      Hereditary (extension V D.code G) (vertex κ) (boundedPower (extension V D.code G) κ) := by
  intro D G gen
  let W := extension V D.code G
  have hP := hereditary_ground_of_sequences v pw hk H kV hlt seq
  have p := D.posetIn v (hereditarySets_subset v hP)
  have hp : Hereditary V (vertex κ) (ZFSet.range D.code) := D.range_code.symm ▸ hP
  have ht := SetFormula.GenericOver.top_mem gen p
  letI : Infinite κ.ord.toType := Cardinal.infinite_iff.mpr (by simpa using hk.1)
  let N := smallPower V κ (checkRectangle (vertex κ) D.code)
  have hN : N ∈ hereditarySets V κ.ord.toType := smallPower_hereditary v pw H hk kV
    (checkRectangle_hereditary v D.code kV (OrdinalPairing.pairing hk.1).toEquiv (OrdinalPairing.graph_mem v hk.1 kV) hp)
  let T := hereditarySets V κ.ord.toType
  let m := hereditary_model v hk.1 kV
  let pT := p.hereditary v hk.1 kV hp
  let C := modelNameCodes N D.code
  have hC : C ∈ T := modelNameCodes_mem m pT hN
  obtain ⟨B,cover⟩ := nameValues_mem m pT D.code_injective ht ⟨C,hC⟩ (by
    intro x hx
    change x ∈ N.sep (fun z => ∃ a : Name D.Condition, a.code D.code = z) at hx
    exact (ZFSet.mem_sep.1 hx).2)
  have hB : Hereditary W (vertex κ) B.1 := (Set.ext_iff.1 (hereditaryExtension_eq hk.1 D.code_injective v p kV hp gen) B.1).1 B.2
  have w := p.extension_zfc v D.code_injective gen
  apply hereditary_of_subset w hB (boundedPower_mem w (extension_powerSet v pw p D.code_injective gen)
    (ground_subset_extension v (p.conditions ⊤) ht kV))
  intro s hs
  obtain ⟨sW,d,hd,sub⟩ := mem_boundedPower.1 hs
  obtain ⟨σ,hσ,rfl⟩ := bounded_nice_name v pw H hk hn hlt kV seq G gen d hd s sW sub
  apply cover σ
  change σ.code D.code ∈ N.sep (fun z => ∃ a : Name D.Condition, a.code D.code = z)
  exact ZFSet.mem_sep.2 ⟨hσ,σ,rfl⟩

/-- After Coll(ν,<κ), the set of all bounded subsets of κ is in H(κ⁺) of V[G].
The power-set bound below κ is computed in the ground model. -/
theorem boundedPower_hereditary (v : ZFCMinus V) (pw : HasPowerSet V) (H : StrongLimitIn V κ)
    (hk : κ.IsRegular) (hn : ν.IsRegular) (hlt : ν < κ) (kV : ordinalSet κ ∈ V)
    (seq : HasOrdinalSequences V ν κ) :
    let D := collapse v ν (aleph0_pos.trans_le hn.1) (ordinalSet ν) (ordinalSet κ)
    ∀ (G : Set D.Condition), GenericOver V D.code G →
      Hereditary (extension V D.code G) (vertex κ) (boundedPower (extension V D.code G) κ) := by
  intro D
  have same : groundPoset ν κ hn.1 = D := by
    change (Poset.mk _ _ : Poset) = Poset.mk _ _
    rw [Poset.mk.injEq]; exact ground_eq_internal v seq kV hlt
  rw [← same]
  exact boundedPower_hereditary_groundPoset v pw H hk hn hlt kV seq

/-- An internal indexing by a subset of κ of the power set of each ordinal below κ. -/
theorem boundedPower_enumeration (v : ZFCMinus V) (pw : HasPowerSet V) (H : StrongLimitIn V κ)
    (hk : κ.IsRegular) (hn : ν.IsRegular) (hlt : ν < κ) (kV : ordinalSet κ ∈ V)
    (seq : HasOrdinalSequences V ν κ) :
    let D := collapse v ν (aleph0_pos.trans_le hn.1) (ordinalSet ν) (ordinalSet κ)
    ∀ (G : Set D.Condition), GenericOver V D.code G → ∀ d ∈ ordinalSet κ,
      Nonempty (Enumeration (extension V D.code G) (vertex κ) (groundElement (powerIn (extension V D.code G) d))) := by
  intro D G gen d hd
  have hν := v.transitive kV (mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal ν) ((size_ordinalSet ν).trans_lt hlt))
  have p := D.posetIn v (carrier_mem v pw hν hν kV)
  have wm := p.extension_zfc v D.code_injective gen
  have bounds := boundedPower_hereditary v pw H hk hn hlt kV seq G gen
  apply Nonempty.intro
  apply Enumeration.elements wm
  apply hereditary_of_subset wm bounds (extension_powerSet v pw p D.code_injective gen d
    (ground_subset_extension v (p.conditions ⊤) (SetFormula.GenericOver.top_mem gen p) (v.transitive kV hd)))
  intro s hs; exact mem_boundedPower.2 ⟨(mem_powerIn.1 hs).2,d,hd,(mem_powerIn.1 hs).1⟩

end
end Levy
