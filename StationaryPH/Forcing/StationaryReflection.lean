import StationaryPH.Forcing.StationarySeed

namespace Forcing
open Set Cardinal FirstOrder Extraction Extraction.InternalSets SetFormula
universe u v
noncomputable section

/-- Stationarity with respect to the clubs whose codes are in W. -/
def StationaryOver {κ : Cardinal.{u}} (W : Set ZFSet.{u}) (S : Set κ.ord.toType) : Prop :=
  ∀ C : Set κ.ord.toType, subsetCode (vertex κ) C ∈ W → IsClub C → (S ∩ C).Nonempty

namespace SetFormula
variable {κ : Cardinal.{u}} {M H : Set ZFSet.{u}}

def isClubSet {α : Type} (c k : α) : Fml α :=
  isSubset c k ⊓ isClosed c k ⊓ allIn k fun i a => exIn (i c) fun j b => isMem (j a) b

def isStationarySet {α : Type} (a k : α) : Fml α :=
  allSets fun i c => (isClubSet c (i k)).imp (exIn c fun j x => isMem x (j (i a)))

theorem realize_club {α : Type} (hM : Transitive M) (ρ : α → M) (c k : α) (hk : (ρ k).1 = kappaSet κ) :
    (isClubSet c k).Realize ρ ↔ ∃ C : Set κ.ord.toType, (ρ c).1 = subsetCode (vertex κ) C ∧ IsClub C := by
  simp only [isClubSet,Language.Formula.realize_inf,realize_isSubset hM,realize_isClosed hM,
    realize_allIn hM,realize_exIn hM,realize_isMem,extend,Sum.elim_inl,Sum.elim_inr,hk]
  let v := vertex κ
  constructor
  · rintro ⟨⟨hsub,hcl⟩,hu⟩
    let C := {i | v i ∈ (ρ c).1}
    have he : (ρ c).1 = subsetCode v C := by
      apply ZFSet.ext; intro z
      rw [mem_subsetCode]
      constructor
      · intro hz
        obtain ⟨i,_,rfl⟩ := mem_subsetCode.1 (hsub hz)
        exact ⟨i,hz,rfl⟩
      · rintro ⟨i,h,rfl⟩; exact h
    refine ⟨C,he,⟨?_,?_⟩⟩
    · intro d hn lim
      apply hcl (v d) (mem_subsetCode.2 ⟨d,trivial,rfl⟩)
      · obtain ⟨a,ha⟩ := hn
        exact ⟨v a,ordinalValue_mem.2 ha⟩
      · intro z hz
        obtain ⟨a,ha,rfl⟩ := mem_ordinalValue_iff.1 hz
        obtain ⟨b,hb,hab,hbd⟩ := lim a ha
        exact ⟨v b,hb,ordinalValue_mem.2 hbd,ordinalValue_mem.2 hab⟩
    · intro a
      obtain ⟨z,hz,haz⟩ := hu (v a) (mem_subsetCode.2 ⟨a,trivial,rfl⟩)
      obtain ⟨b,hb,rfl⟩ := mem_subsetCode.1 (he ▸ hz)
      exact ⟨b,hb,ordinalValue_mem.1 haz⟩
  · rintro ⟨C,he,h⟩
    rw [he]
    refine ⟨⟨?_,SeedSystem.ordinalClosed_of_isClub h⟩,?_⟩
    · intro z hz
      obtain ⟨i,_,hi⟩ := mem_subsetCode.1 hz
      exact mem_subsetCode.2 ⟨i,trivial,hi⟩
    · intro z hz
      obtain ⟨a,_,rfl⟩ := mem_subsetCode.1 hz
      obtain ⟨b,hb,hab⟩ := h.unbounded a
      exact ⟨v b,mem_subsetCode.2 ⟨b,hb,rfl⟩,ordinalValue_mem.2 hab⟩

theorem realize_stationary {α : Type} (hM : Transitive M) (ρ : α → M) (a k : α) {S : Set κ.ord.toType}
    (ha : (ρ a).1 = subsetCode (vertex κ) S) (hk : (ρ k).1 = kappaSet κ) :
    (isStationarySet a k).Realize ρ ↔ StationaryOver M S := by
  rw [isStationarySet,realize_allSets]
  simp only [Language.Formula.realize_imp,realize_exIn hM,realize_isMem,extend,Sum.elim_inr,Sum.elim_inl,ha]
  constructor
  · intro H C hc hcl
    let c : M := ⟨_,hc⟩
    obtain ⟨z,hz,ha'⟩ := H c ((realize_club hM (extend ρ c) (.inr ()) (.inl k) hk).2 ⟨C,rfl,hcl⟩)
    obtain ⟨i,hi,rfl⟩ := mem_subsetCode.1 hz
    exact ⟨i,(val_mem_subsetCode ordinalValue_injective).1 ha',hi⟩
  · intro h c hc
    obtain ⟨C,he,hcl⟩ := (realize_club hM (extend ρ c) (.inr ()) (.inl k) hk).1 hc
    obtain ⟨i,hS,hC⟩ := h C (he ▸ c.2) hcl
    exact ⟨_,he.symm ▸ mem_subsetCode.2 ⟨i,hC,rfl⟩,mem_subsetCode.2 ⟨i,hS,rfl⟩⟩

/-- Stationarity transfers along an elementary embedding fixing κ and the subset in question. -/
theorem stationaryOver_iff (hM : Transitive M) (hH : Transitive H) (j : M ↪ₑ[setLanguage] H)
    {S : Set κ.ord.toType} (hS : subsetCode (vertex κ) S ∈ M) (hk : kappaSet κ ∈ M)
    (hjS : (j ⟨_,hS⟩).1 = subsetCode (vertex κ) S) (hjk : (j ⟨_,hk⟩).1 = kappaSet κ) :
    StationaryOver M S ↔ StationaryOver H S := by
  let ρ := ![(⟨_,hS⟩ : M),⟨_,hk⟩]
  exact (realize_stationary hM ρ (0 : Fin 2) 1 rfl rfl).symm.trans
    ((j.map_formula _ ρ).symm.trans (realize_stationary hH (j ∘ ρ) (0 : Fin 2) 1 hjS hjk))

namespace GenericLift
variable {P : Type u} [Preorder P] {w : P → ZFSet.{u}} {G : Set P}

def ofInclusion (m : PosetIn M w) (n : PosetIn H w) (j : M ↪ₑ[setLanguage] H) (incl : ∀ a, (j a).1 = a.1)
    (modM : ZFCMinus M) (modH : ZFCMinus H) (hw : Function.Injective w)
    (gM : GenericOver M w G) (gH : GenericOver H w G) : GenericLift j w w G G :=
  ofGenerics m n j modM modH (incl _) id (fun _ => incl _) (incl _) hw hw gM gH (fun _ h => h)

omit [Preorder P] in
theorem inclusion_val {j : M ↪ₑ[setLanguage] H} (J : GenericLift j w w G G)
    (incl : ∀ a, (j a).1 = a.1) (a : extension M w G) : (J.embedding a).1 = a.1 := by
  obtain ⟨z,τ,hτ,rfl⟩ := a
  exact J.val ⟨τ,hτ⟩ τ (incl ⟨τ.code w,hτ⟩).symm

end GenericLift
end SetFormula

theorem SeedSystem.positive_stationaryOver {κ : Cardinal.{u}} {W : Set ZFSet.{u}} {L : Type v}
    {Q : Type u} [Preorder Q] [OrderTop Q] (D : SeedSystem κ W L Q) (hne : Nonempty κ.ord.toType)
    (a : subsets D.ops D.carrier_mem) (ha : a ∉ D.ideal) : StationaryOver W a.1 := by
  intro C hc hclub
  let b : subsets D.ops D.carrier_mem := ⟨C,hc⟩
  by_contra h
  exact ha (D.ideal.lower (show a ≤ bᶜ from fun x hx hC => h ⟨x,hx,hC⟩) (D.club_compl_null b hclub hne))

/-- H(κ⁺)[G] contains every subset of the ground ordinal κ that is in V[G]. -/
theorem subset_in_hereditaryExtension {κ : Cardinal.{u}} {V : Set ZFSet.{u}} {P : Type u}
    [Preorder P] [OrderTop P] {w : P → ZFSet.{u}} {G : Set P}
    (hu : ℵ₀ ≤ κ) (hw : Function.Injective w) (modV : ZFCMinus V) (pV : PosetIn V w)
    (hk : ZFSet.range (vertex κ) ∈ V) (hP : Hereditary V (vertex κ) (ZFSet.range w))
    (gen : GenericOver V w G) (C : Set κ.ord.toType) (hC : subsetCode (vertex κ) C ∈ extension V w G) :
    subsetCode (vertex κ) C ∈ hereditaryExtension V (vertex κ) w G := by
  rw [hereditaryExtension_eq hu hw modV pV hk hP gen]
  have modE := pV.extension_zfc modV hw gen
  have hd := ground_subset_extension modV (pV.conditions ⊤) (gen.top_mem pV) hk
  apply hereditary_of_subset modE (hereditary_carrier modE hu hd) hC
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_subsetCode.1 hx
  exact ZFSet.mem_range.2 ⟨i,rfl⟩

/-- Stationarity lifts from M[G] to V[G] when M is elementary in H(κ⁺) and P is in H(κ⁺). -/
theorem stationary_extension_of_elementary {κ : Cardinal.{u}} {M V : Set ZFSet.{u}}
    {P : Type u} [Preorder P] [OrderTop P] {w : P → ZFSet.{u}} {G : Set P}
    (hw : Function.Injective w) (M₀ : ZFCMinus M) (pM : PosetIn M w) (gM : GenericOver M w G)
    (V₀ : ZFCMinus V) (pV : PosetIn V w) (gV : GenericOver V w G) (hu : ℵ₀ ≤ κ)
    (hk : ZFSet.range (vertex κ) ∈ V) (hP : Hereditary V (vertex κ) (ZFSet.range w))
    (j : M ↪ₑ[setLanguage] {x | Hereditary V (vertex κ) x}) (incl : ∀ a, (j a).1 = a.1)
    (hkw : kappaSet κ ∈ extension M w G) {X : Set κ.ord.toType} (hX : subsetCode (vertex κ) X ∈ extension M w G)
    (hs : StationaryOver (extension M w G) X) : StationaryOver (extension V w G) X := by
  let H := {x | Hereditary V (vertex κ) x}
  have hH : ZFCMinus H := hereditary_model V₀ hu hk
  have posetH : PosetIn H w := by
    refine ⟨fun x => hH.transitive hP (ZFSet.mem_range.2 ⟨x,rfl⟩),hP,?_⟩
    apply hereditary_of_subset V₀ (hereditary_product V₀ hu hk hP hP) pV.order
    intro z hz
    obtain ⟨⟨i,k⟩,_,rfl⟩ := mem_subsetCode.1 hz
    exact ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_range.2 ⟨i,rfl⟩,ZFSet.mem_range.2 ⟨k,rfl⟩⟩
  have hHV : H ⊆ V := by
    intro z hz
    obtain ⟨t,ht,_,hzt,_⟩ := (hereditary_iff V₀.separationReplacement.toSetOperations).1 hz
    exact V₀.transitive ht hzt
  have gH : GenericOver H w G := ⟨gV.up,gV.dir,fun D hd => gV.meets D (hHV hd)⟩
  let J := GenericLift.ofInclusion pM posetH j incl M₀ hH hw gM gH
  have h := (stationaryOver_iff (pM.extension_zfc M₀ hw gM).transitive (posetH.extension_zfc hH hw gH).transitive J.embedding
    hX hkw (J.inclusion_val incl _) (J.inclusion_val incl _)).1 hs
  exact fun C hC => h C (subset_in_hereditaryExtension hu hw V₀ pV hk hP gV C hC)

namespace ProductFactorization
variable {κ : Cardinal.{u}} {M N : Set ZFSet.{u}} {L : Type v} {P Q R : Type u}
    [PartialOrder P] [OrderTop P] [PartialOrder Q] [OrderTop Q] [PartialOrder R] [OrderTop R]
    (A : ProductFactorization κ M N L P Q R)

/-- For M ≺ H(κ⁺), every positive internal set meets every club in V[G]. -/
theorem positive_stationary {V : Set ZFSet.{u}}
    (V₀ : ZFCMinus V) (pV : PosetIn V A.w) (gV : GenericOver V A.w A.G)
    (hu : ℵ₀ ≤ κ) (hk : ZFSet.range (vertex κ) ∈ V) (hP : Hereditary V (vertex κ) (ZFSet.range A.w))
    (j : M ↪ₑ[setLanguage] {x | Hereditary V (vertex κ) x}) (incl : ∀ a, (j a).1 = a.1)
    (a : A.productLift.algebra) (ha : a ∉ A.seed.ideal) : StationaryOver (extension V A.w A.G) a.1 := by
  have hne := Ordinal.toType_nonempty_iff_ne_zero.2 (mt Cardinal.ord_eq_zero.1 (aleph0_pos.trans_le hu).ne')
  exact stationary_extension_of_elementary A.hw A.model A.poset A.groundGeneric V₀ pV gV hu hk hP j incl
    A.seed.carrier_mem a.2 (A.seed.positive_stationaryOver hne a ha)

/-- The stationary conclusion in the proof of Theorem 1.2 for a coloring in M[G]. -/
theorem stationary_extraction {U : NormalMUltrafilter M (vertex κ)} (N₀ : TransitiveUltrapower U)
    (hN : N = SetFormula.target N₀) (hU : U.WeaklyAmenable)
    (hj : ∀ (a : M), (A.j a).1 = N₀.j A.model.separationReplacement
      (show ZFSet.range (vertex κ) ∈ M from (range_eq_subsetCode _).symm ▸ A.kappa_mem) a.1 a.2)
    (hP : Hereditary M (vertex κ) (ZFSet.range A.w)) {V : Set ZFSet.{u}} {μ : Cardinal.{u}}
    (hreg : κ.IsRegular) (hu : ℵ₀ < μ) (hμ : μ ≤ κ) (hm : ClosedSequencesIn V M μ)
    (hn : NoNewSequences V μ) (hmV : ∃ a ∈ V, ∀ x ∈ M, x ∈ a) (hq : InternallyClosed N A.v μ) (hsep : Separative Q)
    (V₀ : ZFCMinus V) (pV : PosetIn V A.w) (gV : GenericOver V A.w A.G)
    (hk : ZFSet.range (vertex κ) ∈ V) (hPV : Hereditary V (vertex κ) (ZFSet.range A.w))
    (j : M ↪ₑ[setLanguage] {x | Hereditary V (vertex κ) x}) (incl : ∀ a, (j a).1 = a.1)
    (c : PairColoring κ.ord.toType) (hc : Coding.coloringGraph (vertex κ) c ∈ extension M A.w A.G) :
    ∃ (i : ℕ) (X : Set κ.ord.toType), subsetCode (vertex κ) X ∈ extension V A.w A.G ∧
      StationaryOver (extension V A.w A.G) X ∧ ∀ F : Finset κ.ord.toType, ↑F ⊆ X →
      StationaryOver (extension V A.w A.G) (gamma c i X F) := by
  have hMV : M ⊆ V := by
    intro x hx
    have h := (j ⟨x,hx⟩).2
    rw [show (j ⟨x,hx⟩).1 = x from incl _] at h
    obtain ⟨t,ht,_,hz,_⟩ := (hereditary_iff V₀.separationReplacement.toSetOperations).1 h
    exact V₀.transitive ht hz
  obtain ⟨i,X,hX,hy⟩ := A.extraction_of_groundClosure N₀ hN hU hj hP hreg hu hμ hm hn hmV hq hsep c hc
  have stat := A.positive_stationary V₀ pV gV (hu.le.trans hμ) hk hPV j incl
  obtain ⟨τ,hτ,hval⟩ := X.2
  refine ⟨i,X.1,⟨τ,hMV hτ,hval⟩,stat X hX,?_⟩
  intro F hF
  obtain ⟨Y,hY,hY'⟩ := hy F hF
  exact hY ▸ stat Y hY'

end ProductFactorization

end
end Forcing
