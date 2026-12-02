import StationaryPH.Threading.Names.Cosets
import Mathlib.Algebra.Group.ULift

namespace Threading
open Set Forcing Forcing.SetFormula Extraction.InternalSets Cardinal Filter
universe u
noncomputable section

theorem trivializes_of_coset_map {K A B : Type u} [LinearOrder K] [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (ρ : B → A) (hρ : ∀ x y z, f z = x-y → z = ρ x-ρ y)
    {Φ : Total K A} {ψ : One (univ : Set K) B} (ht : Trivializes (mapTwo f Φ) ψ) :
    Trivializes Φ (fun i x => ρ (ψ i x)) := by
  intro a b h
  have he := Germ.coe_eq.mp (ht a b h)
  apply Germ.coe_eq.mpr
  filter_upwards [he] with x hx
  exact hρ _ _ _ hx

theorem internal_map_nontrivial {V : Set ZFSet.{u}} (v : ZFCMinus V) {K A B : Type u} [LinearOrder K]
    [AddCommGroup A] [AddCommGroup B] (j : Position K ↪ ZFSet.{u}) (a : GroupIn V A) (b : GroupIn V B)
    (f : A →+ B) (hi : Function.Injective f) (hf : graph a.code (b.code ∘ f) ∈ V)
    (Φ : Total K A) (hΦ : subsetCode (positionCode j a.code).two (twoGraph Φ) ∈ V)
    (non : ∀ ψ : One (univ : Set K) A, subsetCode (positionCode j a.code).one (oneGraph ψ) ∈ V → ¬Trivializes Φ ψ) :
    subsetCode (positionCode j b.code).two (twoGraph (mapTwo f Φ)) ∈ V ∧
    ∀ ψ : One (univ : Set K) B, subsetCode (positionCode j b.code).one (oneGraph ψ) ∈ V → ¬Trivializes (mapTwo f Φ) ψ := by
  obtain ⟨ρ,hρ,diff⟩ := a.coset_map v b f hi hf
  exact ⟨mapTwo_mem v j Φ f hΦ hf,fun ψ hψ ht => non _ (mapOne_mem v j ψ ρ hψ hρ) (trivializes_of_coset_map f ρ diff ht)⟩

private abbrev OrdType (κ : Cardinal.{u}) := κ.ord.toType

private theorem generic_nontrivial_of_cyclic_image {κ : Cardinal.{u}} [OrderBot (OrdType κ)]
    {A C B : Type u} [AddCommGroup A] [AddCommGroup C] [AddCommGroup B] [Nontrivial C]
    {M : Set ZFSet.{u}} {w : Approx (OrdType κ) A → ZFSet.{u}} {G : Set (Approx (OrdType κ) A)}
    (hκ : κ.IsRegular) (hu : ℵ₁ < κ) (W : ZFCMinus M) (P : PosetIn M w) (hw : Function.Injective w) (gen : GenericOver M w G)
    (height : heightSets w ∈ M) (j : Position (OrdType κ) ↪ ZFSet.{u}) (a : GroupIn M C)
    (π : A →+ C) (σ : C →+ A) (hσ : Function.RightInverse σ π) (coords : (positionCode j a.code).coordinates ∈ M)
    (rows : (positionCode j a.code).rows ∈ M) (inc : tagRelation w (positionCode j a.code).two (approximationTags π) ∈ M)
    (g : C) (hg : ∀ x : C, ∃ k : ℤ, k • g = x) (b : GroupIn (extension M w G) B) (f : C →+ B) (fi : Function.Injective f) :
    ∃ Φ : Total (OrdType κ) B, TwoCoherent Φ ∧ subsetCode (positionCode j b.code).two (twoGraph Φ) ∈ extension M w G ∧
      ∀ ψ : One (univ : Set (OrdType κ)) B, subsetCode (positionCode j b.code).one (oneGraph ψ) ∈ extension M w G → ¬ Trivializes Φ ψ := by
  let U := extension M w G
  have ground : M ⊆ U := ground_subset_extension W (P.conditions ⊤) (gen.top_mem P)
  let c : GroupIn U C := ⟨a.code,ground a.carrier,ground a.sub⟩
  let V := P.extension_zfc W hw gen
  have hf := c.cyclic_hom_mem V b f g hg
  obtain ⟨coh,hΦ,non⟩ := generic_projection hκ hu π σ hσ (positionCode j a.code) W P hw gen height coords rows inc
  obtain ⟨mem,non'⟩ := internal_map_nontrivial V j c b f fi hf _ hΦ non
  exact ⟨_,coh.map f,mem,non'⟩

private abbrev K (κ : Cardinal.{0}) := κ.ord.toType
variable {κ : Cardinal.{0}} [OrderBot (K κ)] {M : Set ZFSet.{0}} {w : Approx (K κ) Coefficients → ZFSet.{0}}
    {G : Set (Approx (K κ) Coefficients)}

/-- In the R-generic extension the same family yields a nontrivial two-coherent
family for each nonzero abelian group in the extension, including new groups. -/
theorem generic_nontrivial_all_coefficients (hκ : κ.IsRegular) (hu : ℵ₁ < κ)
    (W : ZFCMinus M) (P : PosetIn M w) (hw : Function.Injective w) (gen : GenericOver M w G)
    (height : heightSets w ∈ M) (j : Position (K κ) ↪ ZFSet.{0}) (C : ∀ i, GroupIn M (CyclicGroup i))
    (coords : ∀ i, (positionCode j (C i).code).coordinates ∈ M)
    (rows : ∀ i, (positionCode j (C i).code).rows ∈ M)
    (inc : ∀ i, tagRelation w (positionCode j (C i).code).two (approximationTags (coefficientProjection i)) ∈ M)
    (B : Type) [AddCommGroup B] [Nontrivial B] (b : GroupIn (extension M w G) B) :
    ∃ Φ : Total (K κ) B, TwoCoherent Φ ∧ subsetCode (positionCode j b.code).two (twoGraph Φ) ∈ extension M w G ∧
      ∀ ψ : One (univ : Set (K κ)) B, subsetCode (positionCode j b.code).one (oneGraph ψ) ∈ extension M w G → ¬ Trivializes Φ ψ := by
  obtain ⟨i,f,fi⟩ := cyclic_subgroup B
  letI := cyclic_nontrivial i
  exact generic_nontrivial_of_cyclic_image hκ hu W P hw gen height j (C i) (coefficientProjection i) (DirectSum.of CyclicGroup i)
    (fun _ => DFinsupp.single_eq_same) (coords i) (rows i) (inc i) (1 : ZMod i.val)
    (fun x => by obtain ⟨k,hk⟩ := ZMod.intCast_surjective x; exact ⟨k,by simpa only [zsmul_one] using hk⟩) b f fi

/-- The coordinate projection, with both groups in universe u. -/
def liftedProjection (i : CyclicIndex) : ULift.{u} Coefficients →+ ULift.{u} (CyclicGroup i) :=
  AddEquiv.ulift.symm.toAddMonoidHom.comp ((coefficientProjection i).comp AddEquiv.ulift.toAddMonoidHom)

/-- The model-relative coefficient conclusion of Theorem 1.3 in every universe. -/
theorem generic_nontrivial_all_coefficients_univ {κ : Cardinal.{u}} [OrderBot (OrdType κ)]
    {M : Set ZFSet.{u}} {w : Approx (OrdType κ) (ULift.{u} Coefficients) → ZFSet.{u}}
    {G : Set (Approx (OrdType κ) (ULift.{u} Coefficients))} (hκ : κ.IsRegular) (hu : ℵ₁ < κ)
    (W : ZFCMinus M) (P : PosetIn M w) (hw : Function.Injective w) (gen : GenericOver M w G)
    (height : heightSets w ∈ M) (j : Position (OrdType κ) ↪ ZFSet.{u}) (C : ∀ i, GroupIn M (ULift.{u} (CyclicGroup i)))
    (coords : ∀ i, (positionCode j (C i).code).coordinates ∈ M)
    (rows : ∀ i, (positionCode j (C i).code).rows ∈ M)
    (inc : ∀ i, tagRelation w (positionCode j (C i).code).two (approximationTags (liftedProjection i)) ∈ M)
    (B : Type u) [AddCommGroup B] [Nontrivial B] (b : GroupIn (extension M w G) B) :
    ∃ Φ : Total (OrdType κ) B, TwoCoherent Φ ∧ subsetCode (positionCode j b.code).two (twoGraph Φ) ∈ extension M w G ∧
      ∀ ψ : One (univ : Set (OrdType κ)) B, subsetCode (positionCode j b.code).one (oneGraph ψ) ∈ extension M w G → ¬ Trivializes Φ ψ := by
  obtain ⟨i,f,fi⟩ := cyclic_subgroup B
  letI := cyclic_nontrivial i
  let e : ULift.{u} (CyclicGroup i) ≃+ CyclicGroup i := AddEquiv.ulift
  let s : ULift.{u} (CyclicGroup i) →+ ULift.{u} Coefficients :=
    AddEquiv.ulift.symm.toAddMonoidHom.comp ((DirectSum.of CyclicGroup i).comp e.toAddMonoidHom)
  apply generic_nontrivial_of_cyclic_image hκ hu W P hw gen height j (C i) (liftedProjection i) s
    (fun _ => e.injective DFinsupp.single_eq_same) (coords i) (rows i) (inc i)
    (e.symm (1 : ZMod i.val)) _ b (f.comp e.toAddMonoidHom) (fi.comp e.injective)
  intro x
  obtain ⟨k,hk⟩ := ZMod.intCast_surjective (e x)
  exact ⟨k,e.injective (by simpa only [map_zsmul,AddEquiv.apply_symm_apply,zsmul_one] using hk)⟩

end
end Threading
