import StationaryPH.Roos.Primitives
import StationaryPH.Roos.Resolution

namespace Roos
open CategoryTheory Opposite
universe u
variable {P : Type u} [Preorder P] {G : System.{u,u} P} (I : InjectiveResolution G)
noncomputable section

private abbrev inclusion : G ⟶ I.cocomplex.X 0 := I.ι.f 0
private abbrev d₀ := I.cocomplex.d 0 1
private abbrev d₁ := I.cocomplex.d 1 2

private theorem injective_at (x : P) : Function.Injective (component (inclusion I) x) :=
  (AddCommGrp.mono_iff_injective _).1 (inferInstance : Mono ((I.ι.f 0).app (op x)))

private theorem exact_at_zero (x : P) :
    (component (d₀ I) x).ker ≤ (component (inclusion I) x).range := component_exact I.exact₀ x

private theorem exact_at_one (x : P) :
    (component (d₁ I) x).ker ≤ (component (d₀ I) x).range := component_exact (I.exact_succ 0) x

private def cocycleClass : primitives (inclusion I) →+ H1 G :=
  (QuotientAddGroup.mk' _).comp ((AddMonoidHom.fst _ _).comp (primitives (inclusion I)).subtype)

/-- The compatible cycle determined by the primitive in degree zero of the resolution. -/
def cycleOfPrimitive : primitives (inclusion I) →+ resolutionCycles I where
  toFun p := ⟨⟨mapRows (d₀ I) p.1.2,by
    intro x y h
    apply (sub_eq_zero.mp ?_).symm
    change component (d₀ I) x (p.1.2 x) - res (I.cocomplex.X 1) h (component (d₀ I) y (p.1.2 y)) = 0
    rw [← component_res,← map_sub,← primitive_edge p ⟨x,y,h⟩]
    exact component_zero_of_comp _ _ I.ι_f_zero_comp_complex_d _ _⟩,by
      apply Subtype.ext; funext x
      exact component_zero_of_comp _ _ (I.complex_d_comp 0) _ _⟩
  map_zero' := Subtype.ext (Subtype.ext (map_zero _))
  map_add' p q := Subtype.ext (Subtype.ext (map_add _ _ _))

private def sectionClass : primitives (inclusion I) →+ resolutionH1 I :=
  (QuotientAddGroup.mk' _).comp (cycleOfPrimitive I)

private theorem cocycleClass_surjective : Function.Surjective (cocycleClass I) := by
  intro w
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G).range w
  obtain ⟨a,ha⟩ := exact_of_injective _ (mapCocycle (inclusion I) z)
  exact ⟨⟨(z,a),mk_primitive ha.symm⟩,rfl⟩

private theorem sectionClass_surjective : Function.Surjective (sectionClass I) := by
  intro w
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective (resolutionBoundary I).range w
  have ht (x : P) : t.val.val x ∈ (component (d₀ I) x).range :=
    exact_at_one I x (congrArg (fun v : sections (I.cocomplex.X 2) => v.val x) t.2)
  choose a ha using ht
  have eq : mapRows (d₀ I) a = t.val.val := funext ha
  obtain ⟨z,hz⟩ := exists_cocycle_of_section (inclusion I) (d₀ I) (injective_at I) (exact_at_zero I) a (eq ▸ t.val.property)
  refine ⟨⟨(z,a),mk_primitive hz⟩,?_⟩
  exact congrArg (QuotientAddGroup.mk' _) (Subtype.ext (Subtype.ext eq))

private theorem kernels : (cocycleClass I).ker = (sectionClass I).ker := by
  ext p
  change QuotientAddGroup.mk' _ p.1.1 = 0 ↔ QuotientAddGroup.mk' _ (cycleOfPrimitive I p) = 0
  rw [QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨b,hb⟩
    let a := p.1.2 - mapRows (inclusion I) b
    have hc : a ∈ sections (I.cocomplex.X 0) := by
      apply (compatible_iff _).2
      change coboundary _ (p.1.2 - mapRows _ b) = 0
      rw [map_sub,← map_coboundary,hb,primitive_eq,sub_self]
    refine ⟨⟨a,hc⟩,Subtype.ext (Subtype.ext ?_)⟩
    funext x
    change component (d₀ I) x (p.1.2 x - component (inclusion I) x (b x)) = component (d₀ I) x (p.1.2 x)
    rw [map_sub,component_zero_of_comp (inclusion I) (d₀ I) I.ι_f_zero_comp_complex_d x (b x),sub_zero]
  · rintro ⟨s,hs⟩
    have hv (x : P) : p.1.2 x - s.1 x ∈ (component (inclusion I) x).range := by
      apply exact_at_zero
      change component (d₀ I) x (p.1.2 x - s.1 x) = 0
      rw [map_sub,sub_eq_zero]
      exact (congrArg (fun t : resolutionCycles I => t.1.1 x) hs).symm
    choose b hb using hv
    refine ⟨b,Subtype.ext ?_⟩
    funext e
    apply injective_at I e.src
    change component (inclusion I) e.src (b e.src - res G e.le (b e.tgt)) = _
    rw [map_sub,component_res,hb,hb,map_sub,s.2 _ _ e.le,primitive_edge]
    abel

/-- The degree-one comparison with any injective resolution of the inverse system. -/
def h1EquivResolution : H1 G ≃+ resolutionH1 I :=
  (QuotientAddGroup.quotientKerEquivOfSurjective (cocycleClass I) (cocycleClass_surjective I)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (kernels I)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective (sectionClass I) (sectionClass_surjective I)))

/-- The comparison sends a cocycle to the differential of any primitive in the injective object. -/
theorem h1EquivResolution_primitive (p : primitives (I.ι.f 0)) :
    h1EquivResolution I (QuotientAddGroup.mk' _ p.1.1) = QuotientAddGroup.mk' _ (cycleOfPrimitive I p) := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective (cocycleClass I) (cocycleClass_surjective I)
  have eq : e.symm (cocycleClass I p) = QuotientAddGroup.mk' _ p :=
    e.symm_apply_eq.2 rfl
  change (QuotientAddGroup.quotientKerEquivOfSurjective (sectionClass I) (sectionClass_surjective I)) ((QuotientAddGroup.quotientAddEquivOfEq
    (kernels I)) (e.symm (cocycleClass I p))) = _
  rw [eq]
  exact congrArg (QuotientAddGroup.quotientKerEquivOfSurjective (sectionClass I) (sectionClass_surjective I))
    (QuotientAddGroup.quotientAddEquivOfEq_mk (kernels I) p)

end
end Roos
