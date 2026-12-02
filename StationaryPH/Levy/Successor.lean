import StationaryPH.Levy.Surjection

namespace Levy
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section

/-- The graph of a surjection from d onto a. -/
def Surjection (r d a : ZFSet.{u}) :=
  r ⊆ ZFSet.prod d a ∧ Functional r ∧
    (∀ i ∈ d, ∃ b ∈ a, ZFSet.pair i b ∈ r) ∧ (∀ b ∈ a, ∃ i ∈ d, ZFSet.pair i b ∈ r)

/-- An initial ordinal in W. -/
def IsCardinalIn (W : Set ZFSet.{u}) (a : ZFSet.{u}) :=
  a ∈ W ∧ a.IsOrdinal ∧ ∀ d ∈ a, ¬ ∃ r ∈ W, Surjection r d a

theorem Surjection.size_le {r d a : ZFSet.{u}} (h : Surjection r d a) : size a ≤ size d := by
  have pick (j : Shrink.{u} a.toSet) := h.2.2.2 _ ((equivShrink a.toSet).symm j).2
  choose i hi hg using pick
  let f (j : Shrink.{u} a.toSet) := equivShrink d.toSet ⟨i j,hi j⟩
  apply mk_le_of_injective (f := f)
  intro j k he
  have eq : i j = i k := congrArg Subtype.val ((equivShrink d.toSet).injective he)
  apply (equivShrink a.toSet).symm.injective
  exact Subtype.ext (h.2.1 _ _ _ (hg j) (by rw [eq]; exact hg k))

theorem ordinalSet_isCardinalIn (W : Set ZFSet.{u}) (κ : Cardinal.{u}) (hk : ordinalSet κ ∈ W) :
    IsCardinalIn W (ordinalSet κ) := by
  refine ⟨hk,ordinalSet_isOrdinal κ,?_⟩
  rintro d hd ⟨r,_,hs⟩
  exact (not_le_of_gt (size_lt_of_mem hd)) ((size_ordinalSet κ).symm.trans_le hs.size_le)

/-- In the extension, κ is the least initial ordinal above ν, when the endpoints
are cardinals of the ambient universe containing the generic filter. -/
theorem successor_in_extension {ν κ : Cardinal.{u}} {V : Set ZFSet.{u}} (v : ZFCMinus V)
    (hinf : ℵ₀ ≤ ν) (hlt : ν < κ) (hk : ordinalSet κ ∈ V) :
    let d := ordinalSet ν
    let k := ordinalSet κ
    let D := collapse v ν (aleph0_pos.trans_le hinf) d k
    D.carrier ∈ V → ∀ G, GenericOver V D.code G →
      let W := extension V D.code G
      IsCardinalIn W d ∧ IsCardinalIn W k ∧ d ∈ k ∧
        ∀ a ∈ k, d ∈ a → ¬ IsCardinalIn W a := by
  intro d k D hP G gen W
  have hdk : d ∈ k := mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal ν) ((size_ordinalSet ν).trans_lt hlt)
  have hd := v.transitive hk hdk
  have poset := D.posetIn v hP
  have ground := ground_subset_extension v (poset.conditions ⊤) (SetFormula.GenericOver.top_mem gen poset)
  refine ⟨ordinalSet_isCardinalIn W ν (ground hd),ordinalSet_isCardinalIn W κ (ground hk),hdk,?_⟩
  intro a ha hda hc
  obtain ⟨r,hr,hs⟩ := genericSurjection v hinf hP hd hk gen ha (ZFSet.mem_asymm hda) ⟨d,hda⟩
  exact hc.2.2 d hda ⟨r,hr,hs⟩

end
end Levy
