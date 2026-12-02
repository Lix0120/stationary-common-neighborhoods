import StationaryPH.Forcing.ProductBoolean
import StationaryPH.Forcing.ExtensionChoice
import StationaryPH.Forcing.ProductNameCodes
import StationaryPH.Forcing.FormulaCalculus

namespace Forcing
open Set Cardinal FirstOrder Extraction Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {M N : Set ZFSet.{u}} {P Q R : Type u}

namespace Name

/-- Two presentations with the same ordinary name code are forced equal. -/
theorem forcesEq_of_code_eq {T : Type u} [Preorder T] {w : T → ZFSet.{u}} (hw : Function.Injective w)
    (a b : Name T) (h : a.code w = b.code w) (p : T) : a.ForcesEq b p := by
  induction a generalizing b p with
  | mk I a s ih =>
    cases b with | mk J b t =>
      constructor
      · intro i q _ hq
        have hp := (Name.mk I a s).pair_mem_code w i
        obtain ⟨j,hc,ht⟩ := Name.exists_tag_of_pair_mem_code w (Name.mk J b t) (h ▸ hp)
        exact ⟨q,le_rfl,j,hq.trans_eq (hw ht).symm,ih i _ hc.symm q⟩
      · intro j q _ hq
        have hp := (Name.mk J b t).pair_mem_code w j
        obtain ⟨i,hc,ht⟩ := Name.exists_tag_of_pair_mem_code w (Name.mk I a s) (h.symm ▸ hp)
        exact ⟨q,le_rfl,i,hq.trans_eq (hw ht).symm,ih i _ hc q⟩

end Name

variable [PartialOrder P] [OrderTop P] [PartialOrder Q] [OrderTop Q] [PartialOrder R] [OrderTop R]

/-- The ground embedding used for the Boolean-valued lift over the first-coordinate generic. -/
structure BooleanLift (κ : Cardinal.{u}) (M N : Set ZFSet.{u}) (P Q R : Type u)
    [PartialOrder P] [OrderTop P] [PartialOrder Q] [OrderTop Q] [PartialOrder R] [OrderTop R]
    extends PartialProduct N P Q R where
  ground : ZFCMinus M
  poset : PosetIn M w
  groundGeneric : GenericOver M w G
  j : M ↪ₑ[setLanguage] N
  carrier_eq : (j ⟨ZFSet.range w,poset.carrier⟩).1 = ZFSet.range r
  order_eq : (j ⟨orderCode w,poset.order⟩).1 = orderCode r
  condition_eq : ∀ p, (j ⟨w p,poset.conditions p⟩).1 = r (π.symm (p,⊤))
  kappa_mem : kappaSet κ ∈ M
  fixed : ∀ (a : κ.ord.toType) (ha : vertex κ a ∈ M), (j ⟨_,ha⟩).1 = vertex κ a
  moved : kappaSet κ ∈ (j ⟨_,kappa_mem⟩).1

namespace BooleanLift
variable {κ : Cardinal.{u}} (A : BooleanLift κ M N P Q R)

abbrev W := extension M A.w A.G
abbrev NG := extension N A.w A.G
abbrev names := internalNames N A.r

theorem modelW : ZFCMinus A.W := A.poset.extension_zfc A.ground A.hw A.groundGeneric
theorem modelNG : ZFCMinus A.NG := A.pP.extension_zfc A.model A.hw A.generic

theorem kappaW : kappaSet κ ∈ A.W :=
  ground_subset_extension A.ground (A.poset.conditions ⊤) (A.groundGeneric.top_mem A.poset) A.kappa_mem

include A in
theorem kappaN : kappaSet κ ∈ N := A.model.transitive (A.j ⟨_,A.kappa_mem⟩).2 A.moved

abbrev algebra := subsets A.modelW.separationReplacement A.kappaW
abbrev axis (p : P) := A.π.symm (p,⊤)

/-- A target name with the ordinary code j(τ). -/
def imageName (τ : internalNames M A.w) : A.names :=
  Classical.choose (A.poset.image_is_name_of_collection A.j A.ground A.model.transitive A.carrier_eq τ)

theorem imageName_code (τ : internalNames M A.w) : (A.imageName τ).1.code A.r = (A.j ⟨τ.1.code A.w,τ.2⟩).1 :=
  Classical.choose_spec (A.poset.image_is_name_of_collection A.j A.ground A.model.transitive A.carrier_eq τ)

def name (z : A.W) := A.imageName (nameOfValue z)

theorem image_forces {n : ℕ} (φ : Fml (Fin n)) (τ : Fin n → internalNames M A.w) (p : P)
    (h : Holds (internalNames M A.w) φ τ p) : Holds A.names φ (A.imageName ∘ τ) (A.axis p) :=
  A.poset.preservesForcing A.pR A.j A.axis A.imageName A.condition_eq (fun a => (A.imageName_code a).symm)
    A.carrier_eq A.order_eq (fun ψ => ⟨_,A.poset.definesForcing A.hw A.ground ψ,A.pR.definesForcing A.hr A.model ψ⟩) φ τ p h

/-- A formula true in M[G] is forced at (p,1) after applying j to the names, for some p ∈ G. -/
theorem forced {n : ℕ} (φ : Fml (Fin n)) (z : Fin n → A.W) (h : φ.Realize z) :
    ∃ p ∈ A.G, Holds A.names φ (A.name ∘ z) (A.axis p) := by
  obtain ⟨p,hp,hh⟩ := (A.poset.truth_extension A.ground A.hw A.groundGeneric φ z (nameOfValue ∘ z)
    (fun i => val_nameOfValue _)).1 h
  exact ⟨p,hp,A.image_forces φ _ p hh⟩

theorem eq_names (τ σ : internalNames M A.w) (he : τ.1.val A.G = σ.1.val A.G) :
    ∃ p ∈ A.G, (A.imageName τ).1.ForcesEq (A.imageName σ).1 (A.axis p) := by
  let z : Fin 2 → A.W := ![⟨τ.1.val A.G,τ.1,τ.2,rfl⟩,⟨σ.1.val A.G,σ.1,σ.2,rfl⟩]
  let a : Fin 2 → internalNames M A.w := ![τ,σ]
  let φ := isEq (0 : Fin 2) 1
  have hz : φ.Realize z := (realize_isEq _ _ _).2 he
  obtain ⟨p,hp,h⟩ := (A.poset.truth_extension A.ground A.hw A.groundGeneric φ z a (fun i => by fin_cases i <;> rfl)).1 hz
  exact ⟨p,hp,A.image_forces φ a p h⟩

theorem name_check (z : M) :
    ∃ p ∈ A.G, (A.name ⟨z.1,ground_subset_extension A.ground (A.poset.conditions ⊤)
      (A.groundGeneric.top_mem A.poset) z.2⟩).1.ForcesEq (check (A.j z).1) (A.axis p) := by
  let a : A.W := ⟨z.1,ground_subset_extension A.ground (A.poset.conditions ⊤) (A.groundGeneric.top_mem A.poset) z.2⟩
  let b : internalNames M A.w := ⟨check z.1,A.ground.checkCode_mem A.w (A.poset.conditions ⊤) z.2⟩
  obtain ⟨p,hp,h⟩ := A.eq_names (nameOfValue a) b ((val_nameOfValue a).trans (val_check (A.groundGeneric.top_mem A.poset) z.1).symm)
  have htop : (A.j ⟨A.w ⊤,A.poset.conditions ⊤⟩).1 = A.r ⊤ := (A.condition_eq ⊤).trans (congrArg A.r (map_top A.π.symm))
  have hcode := (A.imageName_code b).trans (map_check A.ground A.model.transitive A.j A.w A.r (A.poset.conditions ⊤) htop z)
  exact ⟨p,hp,Name.forcesEq_trans h (Name.forcesEq_of_code_eq A.hr _ _ hcode _)⟩

theorem project_agree {D E : LowerSet R} {p : P} (hp : p ∈ A.G) (h : ∀ s ≤ A.axis p, s ∈ D ↔ s ∈ E) :
    A.project D = A.project E := by
  apply congrArg Heyting.Regular.toRegular
  apply SetLike.ext; intro q
  have rel {B C : LowerSet R} (he : ∀ s ≤ A.axis p, s ∈ B → s ∈ C) :
      q ∈ A.sectionLower B → q ∈ A.sectionLower C := by
    rintro ⟨t,ht,H⟩
    obtain ⟨u,hu,hut,hup⟩ := A.generic.dir _ ht _ hp
    have h₁ : A.π.symm (u,q) ≤ A.π.symm (t,q) := A.π.symm.monotone ⟨hut,le_rfl⟩
    have h₂ : A.π.symm (u,q) ≤ A.axis p := A.π.symm.monotone ⟨hup,le_top⟩
    exact ⟨u,hu,he _ h₂ (B.lower h₁ H)⟩
  exact ⟨rel (fun s hs => (h s hs).1),rel (fun s hs => (h s hs).2)⟩

theorem section_check (x : ZFSet.{u}) (q : Q) : (A.sectionOf (check x)).ForcesEq (check x) q := by
  induction x using ZFSet.inductionOn generalizing q with
  | h x ih =>
    rw [check_eq (P := R) x,check_eq (P := Q) x]
    constructor
    · intro i t _ _
      exact ⟨t,le_rfl,i.1,le_top,ih _ ((equivShrink x.toSet).symm i.1).2 t⟩
    · intro i t _ _
      have htop : (A.π (⊤ : R)).1 ∈ A.G := by simpa only [map_top] using A.generic.top_mem A.pP
      exact ⟨t,le_rfl,⟨i,htop⟩,by simpa only [map_top] using (le_top : t ≤ ⊤),ih _ ((equivShrink x.toSet).symm i).2 t⟩

/-- The paper's Boolean value of κ ∈ j(τ)_G. -/
def seedValue (a : A.algebra) : RegularOpen Q :=
  memValue (check (kappaSet κ)) (A.sectionOf (A.name ⟨_,a.2⟩).1)

theorem seedValue_eq (a : A.algebra) (τ : internalNames M A.w) (hτ : τ.1.val A.G = subsetCode (vertex κ) a.1)
    (b : Name R) (hb : b.code A.r = (A.j ⟨τ.1.code A.w,τ.2⟩).1) :
    A.seedValue a = memValue (check (kappaSet κ)) (A.sectionOf b) := by
  let z : A.W := ⟨subsetCode (vertex κ) a.1,a.2⟩
  obtain ⟨p,hp,h⟩ := A.eq_names (nameOfValue z) τ ((val_nameOfValue z).trans hτ.symm)
  have hb' := hb.symm ▸ (A.j ⟨τ.1.code A.w,τ.2⟩).2
  have h' := Name.forcesEq_trans h (Name.forcesEq_of_code_eq A.hr (A.imageName τ).1 b ((A.imageName_code τ).trans hb.symm) (A.axis p))
  have he := (A.toPartialProduct.section_eq _ _ (A.name z).2 hb').pos (A.axis p) (by simpa [axis] using hp) h'
  apply Heyting.Regular.coe_injective; apply SetLike.ext; intro q
  have hq := Name.forcesEq_mono (show q ≤ (A.π (A.axis p)).2 by simp [axis]) he
  exact ⟨Name.forcesMem_congr (Name.forcesEq_refl _ q) hq,Name.forcesMem_congr (Name.forcesEq_refl _ q) (Name.forcesEq_symm hq)⟩

theorem project_seed (a : A.algebra) :
    A.project (memValue (check (kappaSet κ)) (A.name ⟨_,a.2⟩).1).val = A.seedValue a := by
  rw [A.toPartialProduct.project_memValue (A.model.checkCode_mem A.r (A.pR.conditions ⊤) A.kappaN) (A.name _).2]
  apply Heyting.Regular.coe_injective; apply SetLike.ext; intro q
  exact ⟨Name.forcesMem_congr (A.section_check _ q) (Name.forcesEq_refl _ q),
    Name.forcesMem_congr (Name.forcesEq_symm (A.section_check _ q)) (Name.forcesEq_refl _ q)⟩

end BooleanLift
end
end Forcing
