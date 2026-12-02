import StationaryPH.Forcing.BooleanLift

namespace Forcing
open Set Cardinal FirstOrder Extraction Extraction.InternalSets SetFormula
universe u
noncomputable section

namespace SetFormula

theorem holds_iff_at {P : Type u} [Preorder P] {T : Set (Name P)} {α : Type}
    {φ ψ : Fml α} {a : α → T} {p : P} (h : Holds T (φ.iff ψ) a p) {q : P} (hq : q ≤ p) :
    Holds T φ a q ↔ Holds T ψ a q := by
  obtain ⟨h,k⟩ := (holds_inf (φ.imp ψ) (ψ.imp φ) a p).1 h
  exact ⟨h q hq,k q hq⟩

end SetFormula

namespace BooleanLift
variable {κ : Cardinal.{u}} {M N : Set ZFSet.{u}} {P Q R : Type u}
    [PartialOrder P] [OrderTop P] [PartialOrder Q] [OrderTop Q] [PartialOrder R] [OrderTop R]
    (A : BooleanLift κ M N P Q R)

abbrev subsetVal (a : A.algebra) : A.W := ⟨subsetCode (vertex κ) a.1,a.2⟩
abbrev seedCheck : A.names := ⟨check (kappaSet κ),A.model.checkCode_mem A.r (A.pR.conditions ⊤) A.kappaN⟩
abbrev groundValue (a : A.algebra) : LowerSet R := (memValue A.seedCheck.1 (A.name (A.subsetVal a)).1).val

theorem groundValue_internal (a : A.algebra) : subsetCode A.r (A.groundValue a) ∈ N := by
  let b := A.name (A.subsetVal a)
  let env : Fin 4 → N := ![⟨ZFSet.range A.r,A.pR.carrier⟩,⟨orderCode A.r,A.pR.order⟩,⟨_,A.seedCheck.2⟩,⟨_,b.2⟩]
  apply A.pR.subset_mem_of_formula A.model (memF (.inr 0) (.inr 1) (.inr 2) (.inr 3) (.inl ())) env
  intro s
  exact realize_memF A.hr A.model A.pR _ _ _ _ _ _ rfl rfl A.seedCheck.1 b.1 s rfl rfl rfl

theorem seed_forced : ∃ p ∈ A.G, A.seedCheck.1.ForcesMem (A.name (A.subsetVal ⊤)).1 (A.axis p) := by
  obtain ⟨p,hp,h⟩ := A.name_check ⟨_,A.kappa_mem⟩
  exact ⟨p,hp,Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_symm h) ((Name.forcesMem_check_iff _ _ _).2 A.moved)⟩

@[simp] theorem value_top : A.seedValue ⊤ = ⊤ := by
  obtain ⟨p,hp,hp'⟩ := A.seed_forced
  rw [← A.project_seed,← A.toPartialProduct.project_top]
  exact A.project_agree hp (fun _ hs => ⟨fun _ => trivial,fun _ => Name.forcesMem_mono hs hp'⟩)

theorem value_inf (a b : A.algebra) : A.seedValue (a ⊓ b) = A.seedValue a ⊓ A.seedValue b := by
  let z : Fin 3 → A.W := ![A.subsetVal (a ⊓ b),A.subsetVal a,A.subsetVal b]
  let φ : Fml (Fin 3) := allSets fun i x => (isMem x (i 0)).iff (isMem x (i 1) ⊓ isMem x (i 2))
  have hz : φ.Realize z := by
    rw [show φ = _ from rfl,realize_allSets]
    intro y
    simp only [Language.Formula.realize_iff,Language.Formula.realize_inf,realize_isMem,extend,Sum.elim_inl,Sum.elim_inr]
    change _ ∈ subsetCode (vertex κ) (a.1 ∩ b.1) ↔ _
    rw [subsetCode_inter ordinalValue_injective,ZFSet.mem_inter]; rfl
  obtain ⟨p,hp,h⟩ := A.forced φ z hz
  have h' := (holds_allSets _ _ _).1 h A.seedCheck
  rw [← A.project_seed,← A.project_seed,← A.project_seed,← A.toPartialProduct.project_inf]
  apply A.project_agree hp
  intro s hs
  exact (holds_iff_at h' hs).trans (holds_inf _ _ _ s)

theorem value_compl (a : A.algebra) : A.seedValue aᶜ = (A.seedValue a)ᶜ := by
  let z : Fin 3 → A.W := ![A.subsetVal aᶜ,A.subsetVal ⊤,A.subsetVal a]
  let φ : Fml (Fin 3) := allSets fun i x => (isMem x (i 0)).iff (isMem x (i 1) ⊓ (isMem x (i 2)).not)
  have hz : φ.Realize z := by
    rw [show φ = _ from rfl,realize_allSets]
    intro y
    simp only [Language.Formula.realize_iff,Language.Formula.realize_inf,Language.Formula.realize_not,realize_isMem,
      extend,Sum.elim_inl,Sum.elim_inr]
    change _ ∈ subsetCode (vertex κ) (a.1)ᶜ ↔ _ ∈ subsetCode (vertex κ) univ ∧ _ ∉ subsetCode (vertex κ) a.1
    rw [show a.1ᶜ = (univ : Set _) \ a.1 by ext; simp,subsetCode_diff ordinalValue_injective,ZFSet.mem_diff]
  obtain ⟨p,hp,h⟩ := A.forced φ z hz
  have h' := (holds_allSets _ _ _).1 h A.seedCheck
  obtain ⟨t,ht,ht'⟩ := A.seed_forced
  obtain ⟨l,hl,hlp,hlt⟩ := A.generic.dir _ hp _ ht
  rw [← A.project_seed,← A.project_seed,← A.toPartialProduct.project_compl (A.groundValue a) (A.groundValue_internal a)]
  apply A.project_agree hl
  intro s hs
  have hsp := hs.trans (A.π.symm.monotone (show (l,⊤) ≤ (p,⊤) from ⟨hlp,le_rfl⟩))
  have hst := hs.trans (A.π.symm.monotone (show (l,⊤) ≤ (t,⊤) from ⟨hlt,le_rfl⟩))
  exact (holds_iff_at h' hsp).trans ((holds_inf _ _ _ s).trans
    ((and_iff_right (Name.forcesMem_mono hst ht')).trans (mem_lower_compl (A.groundValue a) s).symm))

/-- The Boolean homomorphism A ↦ ‖κ ∈ j(τ)_G‖, without a second generic. -/
def seedHom : BoundedLatticeHom A.algebra (RegularOpen Q) where
  toFun := A.seedValue
  map_top' := A.value_top
  map_bot' := by change A.seedValue ⊥ = ⊥; rw [← compl_top, A.value_compl,A.value_top,compl_top]
  map_inf' := A.value_inf
  map_sup' := fun a b => by rw [← compl_compl (a ⊔ b),compl_sup,A.value_compl,A.value_inf,A.value_compl,A.value_compl,← compl_sup,compl_compl]

abbrev ideal := BooleanKernel.ideal A.seedHom

instance proper : A.ideal.IsProper := by
  letI : Nontrivial (RegularOpen Q) := ⟨⟨iota (⊤ : Q),⊥,iota_ne_bot _⟩⟩
  exact BooleanKernel.isProper A.seedHom

def quotientEmbedding : IdealQuotient.Carrier A.ideal ↪o RegularOpen Q := BooleanKernel.quotientEmbedding A.seedHom

end BooleanLift
end
end Forcing
