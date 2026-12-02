import StationaryPH.Roos.Reindex

namespace Roos
open CategoryTheory Opposite
universe u
noncomputable section
variable {P Q : Type u} [Preorder P] [Preorder Q] {π : Q →o P}
variable {G : System.{u,u} P} {H : System.{u,u} Q} {f : (reindex π).obj G ⟶ H}
variable {I : InjectiveResolution G} {J : InjectiveResolution H}

private theorem square {G E : System.{u,u} P} {H F : System.{u,u} Q}
    {i : G ⟶ E} {j : H ⟶ F} {s : (reindex π).obj G ⟶ H} {t : (reindex π).obj E ⟶ F}
    (h : (reindex π).map i ≫ t = s ≫ j) (x : Q) (a : Obj G (π x)) :
    component t x (component i (π x) a) = component j x (component s x a) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h (op x)) a

namespace ResolutionComparison
variable (C : ResolutionComparison π f I J)

private def mapCycles : resolutionCycles I →+ resolutionCycles J where
  toFun z := ⟨mapSections C.one (reindexSections π _ z.val),by
    apply Subtype.ext; funext x
    have hz := congrArg (fun u : sections (I.cocomplex.X 2) => u.val (π x)) z.2
    change component (I.cocomplex.d 1 2) (π x) (z.val.val (π x)) = 0 at hz
    change component (J.cocomplex.d 1 2) x (component C.one x (z.val.val (π x))) = 0
    rw [← square C.differential₁,hz,map_zero]⟩
  map_zero' := Subtype.ext (map_zero ((mapSections C.one).comp (reindexSections π _)))
  map_add' _ _ := Subtype.ext (map_add ((mapSections C.one).comp (reindexSections π _)) _ _)

/-- The map on compatible cycles modulo boundaries induced by comparison of the two resolutions. -/
def map : resolutionH1 I →+ resolutionH1 J :=
  QuotientAddGroup.map _ _ C.mapCycles (by
    rintro _ ⟨a,rfl⟩
    exact ⟨mapSections C.zero (reindexSections π _ a),
      Subtype.ext (Subtype.ext (funext fun x => (square C.differential₀ x (a.val (π x))).symm))⟩)

private def mapPrimitive (p : primitives (I.ι.f 0)) : primitives (J.ι.f 0) :=
  ⟨⟨mapCocycle f (reindexCocycle π p.val.1),fun x => component C.zero x (p.val.2 (π x))⟩,
    mk_primitive (Subtype.ext (by
      funext e
      change component (J.ι.f 0) e.src (component f e.src (p.val.1.val ⟨π e.src,π e.tgt,π.monotone e.le⟩)) = _
      have eq := square C.augmentation e.src (p.val.1.val ⟨π e.src,π e.tgt,π.monotone e.le⟩)
      refine eq.symm.trans ?_
      rw [primitive_edge p ⟨π e.src,π e.tgt,π.monotone e.le⟩,map_sub]
      exact congrArg (fun a => component C.zero e.src (p.val.2 (π e.src)) - a)
        (component_res C.zero e.le (p.val.2 (π e.tgt)))))⟩

/-- Naturality of the comparison with the Roos group, including a change of the index order. -/
theorem naturality (w : H1 G) : C.map (h1EquivResolution I w) =
    h1EquivResolution J (mapOverH1 π f w) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G).range w
  obtain ⟨a,ha⟩ := exact_of_injective (I.cocomplex.X 0) (mapCocycle (I.ι.f 0) z)
  let p : primitives (I.ι.f 0) := ⟨(z,a),mk_primitive ha.symm⟩
  change C.map (h1EquivResolution I (QuotientAddGroup.mk' _ p.val.1)) =
    h1EquivResolution J (QuotientAddGroup.mk' _ (C.mapPrimitive p).val.1)
  rw [h1EquivResolution_primitive,h1EquivResolution_primitive]
  apply congrArg (QuotientAddGroup.mk' _)
  exact Subtype.ext (Subtype.ext (funext fun x => square C.differential₀ x (a (π x))))

end ResolutionComparison
end
end Roos
