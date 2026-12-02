import StationaryPH.Forcing.RegularPreservation
import StationaryPH.Levy.Distributive
import StationaryPH.Levy.Successor

namespace Levy
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {ν κ : Cardinal.{u}} (hν : ν.IsRegular)
local notation "D" => groundPoset ν κ (Cardinal.IsRegular.aleph0_le hν)

/-- Closure of Col(ν,<κ) forces regularity of the checked ground ordinal ν. -/
theorem forces_regular_lower (p : (D).Condition) :
    Holds (univ : Set (Name (D).Condition)) regularOrdinalF (fun _ => ⟨check (ordinalSet ν),trivial⟩) p :=
  forces_regularOrdinal_of_distributive (T := (univ : Set (Name (D).Condition))) hν
    (Descent.distributive_of_closed (groundClosed hν)) (fun y => ⟨check (ordinalValue y),trivial⟩) (fun _ => rfl) _ rfl p

/-- Both ground ordinals ν and κ are forced to remain regular. -/
theorem forces_regular_endpoints (hκ : κ.IsInaccessible) (hlt : ν < κ) (p : (D).Condition) :
    Holds (univ : Set (Name (D).Condition)) regularOrdinalF (fun _ => ⟨check (ordinalSet ν),trivial⟩) p ∧
    Holds (univ : Set (Name (D).Condition)) regularOrdinalF (fun _ => ⟨check (ordinalSet κ),trivial⟩) p :=
  ⟨forces_regular_lower hν p,forces_regular hν hκ hlt p⟩

/-- A regular infinite ordinal of W is an initial ordinal of W. -/
theorem isCardinalIn_of_regular {W : Set ZFSet.{u}} {k : ZFSet.{u}}
    (hk : k ∈ W) (ord : k.IsOrdinal)
    (hreg : ∀ d ∈ k, ∀ g : W, ∃ b ∈ k, ∀ i ∈ d, valueAt g.1 i ∈ k → valueAt g.1 i ∈ b) :
    IsCardinalIn W k := by
  refine ⟨hk,ord,?_⟩
  rintro d hd ⟨r,hr,hs⟩
  obtain ⟨b,hb,bound⟩ := hreg d hd ⟨r,hr⟩
  obtain ⟨i,hi,he⟩ := hs.2.2.2 b hb
  have val : valueAt r i = b := by
    have eq : sectionAt r i = {b} := by
      apply ZFSet.ext; intro z; rw [mem_sectionAt,ZFSet.mem_singleton]
      exact ⟨fun hz => hs.2.1 _ _ _ hz he,fun h => h.symm ▸ he⟩
    simp [valueAt,eq]
  simpa only [val,ZFSet.mem_irrefl] using bound i hi (val.symm ▸ hb)

private theorem ground_eq_collapse {V : Set ZFSet.{u}} (v : ZFCMinus V) (hP : (D).carrier ∈ V) :
    (D) = collapse v ν (aleph0_pos.trans_le hν.1) (ordinalSet ν) (ordinalSet κ) := by
  unfold groundPoset collapse
  rw [Poset.mk.injEq]
  apply ZFSet.ext; intro z; change z ∈ carrier univ ν _ _ ↔ z ∈ carrier V ν _ _
  rw [mem_carrier,mem_carrier]
  exact ⟨fun h => ⟨v.transitive hP (mem_carrier.2 h),h.2⟩,fun h => ⟨trivial,h.2⟩⟩

/-- In the Lévy extension, κ is the successor of ν, and both ordinals are regular.
The proofs of initiality use the forcing preservation at each endpoint. -/
theorem regular_successor_in_extension {V : Set ZFSet.{u}} (v : ZFCMinus V) (hκ : κ.IsInaccessible) (hlt : ν < κ)
    (hk : ordinalSet κ ∈ V) (hP : (D).carrier ∈ V) (G : Set (D).Condition) (gen : GenericOver V (D).code G) :
    let W := extension V (D).code G
    let n := ordinalSet ν
    let k := ordinalSet κ
    IsCardinalIn W n ∧ IsCardinalIn W k ∧ n ∈ k ∧ (∀ a ∈ k, n ∈ a → ¬ IsCardinalIn W a) ∧
    (∀ d ∈ n, ∀ g : W, ∃ b ∈ n, ∀ i ∈ d, valueAt g.1 i ∈ n → valueAt g.1 i ∈ b) ∧
    (∀ d ∈ k, ∀ g : W, ∃ b ∈ k, ∀ i ∈ d, valueAt g.1 i ∈ k → valueAt g.1 i ∈ b) := by
  intro W n k
  have hnk : n ∈ k := mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal ν) ((size_ordinalSet ν).trans_lt hlt)
  have hn := v.transitive hk hnk
  have m := (D).posetIn v hP
  have ground := ground_subset_extension v (m.conditions ⊤) (gen.top_mem m)
  have lower (d) (hd : d ∈ n) (g : W) := extension_bounds_of_distributive hν
    (Descent.distributive_of_closed (groundClosed hν)) v m (D).code_injective gen hn hd g
  have upper (d) (hd : d ∈ k) (g : W) := ground_regular_in_extension hν hκ hlt v m (D).code_injective gen hk hd g
  refine ⟨isCardinalIn_of_regular (ground hn) (ordinalSet_isOrdinal ν) lower,
    isCardinalIn_of_regular (ground hk) (ordinalSet_isOrdinal κ) upper,hnk,?_,lower,upper⟩
  have intermediate (D' : Poset.{u})
      (he : D' = collapse v ν (aleph0_pos.trans_le hν.1) n k) (hD : D'.carrier ∈ V)
      (F : Set D'.Condition) (hF : GenericOver V D'.code F) :
      ∀ a ∈ k, n ∈ a → ¬ IsCardinalIn (extension V D'.code F) a := by
    subst D'
    intro a ha hna hc
    obtain ⟨r,hr,hs⟩ := genericSurjection v hν.1 hD hn hk hF ha (ZFSet.mem_asymm hna) ⟨n,hna⟩
    exact hc.2.2 n hna ⟨r,hr,hs⟩
  exact intermediate (D) (ground_eq_collapse hν v hP) hP G gen

end
end Levy
