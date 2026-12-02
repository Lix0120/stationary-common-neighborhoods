import StationaryPH.Roos.Comparison
import StationaryPH.Roos.Additivity

namespace Roos
open CategoryTheory CategoryTheory.Limits Partition Cardinal
open scoped DirectSum
universe u w
noncomputable section

/-- The first right derived functor of the inverse limit. -/
abbrev limOne {P : Type u} [Preorder P] (G : System.{u,u} P) : AddCommGrp.{u} :=
  ((lim : System.{u,u} P ⥤ AddCommGrp.{u}).rightDerived 1).obj G

/-- The degree-one Roos group computes the first derived inverse limit. -/
def h1EquivLimOne {P : Type u} [Preorder P] (G : System.{u,u} P) : H1 G ≃+ limOne G :=
  (h1EquivResolution (injectiveResolution G)).trans (resolutionEquivRightDerived (injectiveResolution G))

/-- The map of first derived limits obtained by applying compatible sections to a comparison
of injective resolutions after reindexing. -/
def limOneMap {P Q : Type u} [Preorder P] [Preorder Q] (π : Q →o P)
    {G : System.{u,u} P} {H : System.{u,u} Q} (f : (reindex π).obj G ⟶ H) : limOne G →+ limOne H :=
  let I := injectiveResolution G
  let J := injectiveResolution H
  (resolutionEquivRightDerived J).toAddMonoidHom.comp
    ((resolutionComparison π f I J).map.comp (resolutionEquivRightDerived I).symm.toAddMonoidHom)

theorem h1EquivLimOne_naturality {P Q : Type u} [Preorder P] [Preorder Q] (π : Q →o P)
    {G : System.{u,u} P} {H : System.{u,u} Q} (f : (reindex π).obj G ⟶ H) (z : H1 G) :
    limOneMap π f (h1EquivLimOne G z) = h1EquivLimOne H (mapOverH1 π f z) := by
  let I := injectiveResolution G
  let J := injectiveResolution H
  let C := resolutionComparison π f I J
  change resolutionEquivRightDerived J (C.map ((resolutionEquivRightDerived I).symm
    (resolutionEquivRightDerived I (h1EquivResolution I z)))) = _
  rw [AddEquiv.symm_apply_apply,C.naturality]
  rfl

variable {P : ℕ → Type u} [∀ j, Preorder (P j)] (G : ∀ j, System.{u,u} (P j))

private def projection (P : ℕ → Type u) [∀ i, Preorder (P i)] (j : ℕ) : ((i : ℕ) → P i) →o P j :=
  ⟨fun x => x j,fun _ _ h => h j⟩

attribute [-instance] CategoryTheory.pi' CategoryTheory.pi in
/-- The inclusion of a summand after restriction along the coordinate projection. -/
def inclusionOfSystem (j : ℕ) : (reindex (projection P j)).obj (G j) ⟶ sumSystem P G where
  app x := AddCommGrp.ofHom (DirectSum.of (fun i => ↥(Obj (G i) (x.unop i))) j)
  naturality {x y} h := by
    ext a i
    change DirectSum.of (fun i => ↥(Obj (G i) (y.unop i))) j (res (G j) (leOfHom h.unop j) a) i =
      res (G i) (leOfHom h.unop i) (DirectSum.of (fun i => ↥(Obj (G i) (x.unop i))) j a i)
    by_cases hi : j = i
    · subst i; simp only [DirectSum.of_eq_same]
    · simp [DirectSum.of_eq_of_ne _ _ _ hi]

private theorem mapOverH1_inclusion (j : ℕ) : mapOverH1 (projection P j) (inclusionOfSystem G j) = includeH1 G j := by
  apply AddMonoidHom.ext
  intro g
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary (G j)).range g
  apply congrArg (QuotientAddGroup.mk' (coboundary (sumSystem P G)).range)
  apply Subtype.ext
  rfl

/-- The map in (8.2), induced on injective resolutions by the projections and the summand inclusions. -/
def sumLimOne : (⨁ j, ↥(limOne (G j))) →+ limOne (sumSystem P G) :=
  DirectSum.toAddMonoid (fun j => limOneMap (projection P j) (inclusionOfSystem G j))

private def coordinateEquiv : (⨁ j, ↥(limOne (G j))) ≃+ (⨁ j, H1 (G j)) :=
  DFinsupp.mapRange.addEquiv (fun j => (h1EquivLimOne (G j)).symm)

private theorem coordinateEquiv_of (j : ℕ) (v : limOne (G j)) :
    coordinateEquiv G (DirectSum.of _ j v) = DirectSum.of _ j ((h1EquivLimOne (G j)).symm v) :=
  DFinsupp.mapRange_single (hf := fun i => ((h1EquivLimOne (G i)).symm).map_zero)

variable [∀ j, Nonempty (P j)] [∀ j, IsDirected (P j) (· ≤ ·)]

/-- Equation (8.2) for the first right derived inverse limit. -/
def sumLimOneEquiv (ph : PH ((j : ℕ) → P j) 1 ℕ) :
    (⨁ j, ↥(limOne (G j))) ≃+ limOne (sumSystem P G) :=
  (coordinateEquiv G).trans
    ((sumH1Equiv G ph).trans (h1EquivLimOne (sumSystem P G)))

@[simp] theorem sumLimOneEquiv_apply (ph : PH ((j : ℕ) → P j) 1 ℕ) (x) :
    sumLimOneEquiv G ph x = sumLimOne G x := by
  induction x using DirectSum.induction_on with
  | H_zero => simp
  | H_plus x y hx hy => rw [map_add,map_add,hx,hy]
  | H_basic j v =>
    obtain ⟨z,rfl⟩ := (h1EquivLimOne (G j)).surjective v
    rw [sumLimOne,DirectSum.toAddMonoid_of,h1EquivLimOne_naturality,mapOverH1_inclusion]
    change h1EquivLimOne (sumSystem P G) (sumH1 G (coordinateEquiv G (DirectSum.of _ j ((h1EquivLimOne (G j)) z)))) = _
    rw [coordinateEquiv_of,AddEquiv.symm_apply_apply,sumH1,DirectSum.toAddMonoid_of]

/-- Corollary 8.6 under the product partition hypothesis of Corollary 8.4. -/
theorem corollary_8_6 {κ μ : Cardinal.{w}} (hκ : κ.IsRegular) (hμ : μ.IsRegular)
    (hu : ℵ₀ < κ) (hv : ℵ₀ < μ) (ht : ∀ j, TukeyLE (P j) (κ.ord.toType × μ.ord.toType))
    (ph : PH (κ.ord.toType × μ.ord.toType) 1 ℕ) : Function.Bijective (sumLimOne G) := by
  let h := ph_countable_product hκ hμ hu hv ht ph
  have eq : ⇑(sumLimOne G) = ⇑(sumLimOneEquiv G h) := funext (fun x => (sumLimOneEquiv_apply G h x).symm)
  rw [eq]
  exact (sumLimOneEquiv G h).bijective

end
end Roos
