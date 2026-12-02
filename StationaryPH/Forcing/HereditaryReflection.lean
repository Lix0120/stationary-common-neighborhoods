import StationaryPH.Forcing.StationaryReflection

namespace Forcing
open Set Cardinal FirstOrder Extraction Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {M V : Set ZFSet.{u}} {κ : Cardinal.{u}} {P : Type u} [Preorder P] [OrderTop P]
  {w : P → ZFSet.{u}} {G : Set P}

/-- Lemma 3.4. The elementary embedding of the two generic extensions is inclusion. -/
theorem elementary_hereditary_extension (hκ : ℵ₀ ≤ κ) (modV : ZFCMinus V) (modM : ZFCMinus M)
    (hw : Function.Injective w) (pV : PosetIn V w) (pM : PosetIn M w)
    (hk : ZFSet.range (vertex κ) ∈ V) (hP : Hereditary V (vertex κ) (ZFSet.range w))
    (j : M ↪ₑ[setLanguage] hereditarySets V κ.ord.toType) (incl : ∀ a, (j a).1 = a.1)
    (gen : GenericOver V w G) :
    ∃ e : extension M w G ↪ₑ[setLanguage] hereditarySets (extension V w G) κ.ord.toType, ∀ a, (e a).1 = a.1 := by
  have posetH := pV.hereditary modV hκ hk hP
  have modelH := hereditary_model modV hκ hk
  have gH : GenericOver (hereditarySets V κ.ord.toType) w G :=
    ⟨gen.up,gen.dir,fun D hD => gen.meets D (hereditarySets_subset modV hD)⟩
  have hMH : M ⊆ hereditarySets V κ.ord.toType := fun {z} hz => by
    have h := (j ⟨z,hz⟩).2
    rwa [incl ⟨z,hz⟩] at h
  have gM : GenericOver M w G := ⟨gen.up,gen.dir,fun D hD => gH.meets D (hMH hD)⟩
  let J := GenericLift.ofInclusion pM posetH j incl modM modelH hw gM gH
  rw [← show hereditaryExtension V (vertex κ) w G = hereditarySets (extension V w G) κ.ord.toType from
    hereditaryExtension_eq hκ hw modV pV hk hP gen]
  exact ⟨J.embedding,J.inclusion_val incl⟩

/-- Lemma 3.4, the ideal conclusion for an elementary submodel of H(κ⁺). -/
theorem positive_stationary_of_elementary {W : Set ZFSet.{u}} (hκ : ℵ₀ ≤ κ) (modV : ZFCMinus V) (modW : ZFCMinus W)
    (hk : ZFSet.range (vertex κ) ∈ V) (hWκ : kappaSet κ ∈ W)
    (j : W ↪ₑ[setLanguage] hereditarySets V κ.ord.toType) (incl : ∀ a, (j a).1 = a.1)
    (I : Order.Ideal (subsets modW.separationReplacement hWκ))
    (hI : ∀ b : subsets modW.separationReplacement hWκ, IsClub b.1 → bᶜ ∈ I)
    (a : subsets modW.separationReplacement hWκ) (ha : a ∉ I) : StationaryOver V a.1 := by
  have localStat : StationaryOver W a.1 := by
    intro C hc hclub
    let b : subsets modW.separationReplacement hWκ := ⟨C,hc⟩
    by_contra h
    exact ha (I.lower (show a ≤ bᶜ from fun z hz hC => h ⟨z,hz,hC⟩) (hI b hclub))
  have H := (stationaryOver_iff modW.transitive hereditarySets_transitive j a.2 hWκ (incl _) (incl _)).1 localStat
  intro C hc
  apply H C
  apply hereditary_of_subset modV (hereditary_carrier modV hκ hk) hc
  intro z hz; obtain ⟨k,_,rfl⟩ := mem_subsetCode.1 hz; exact ZFSet.mem_range.2 ⟨k,rfl⟩

end
end Forcing
