import StationaryPH.Forcing.PreimageName
import StationaryPH.Forcing.BooleanClubs

namespace Forcing.BooleanLift
open Set Cardinal FirstOrder Extraction Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {κ : Cardinal.{u}} {M N : Set ZFSet.{u}} {P Q R : Type u}
    [PartialOrder P] [OrderTop P] [PartialOrder Q] [OrderTop Q] [PartialOrder R] [OrderTop R]
    (A : BooleanLift κ M N P Q R)

theorem project_tail (q : Q) : A.project (iota (A.π.symm (⊤,q))).val = iota q := by
  have row (p : P) (t : Q) : A.π.symm (p,t) ∈ (iota (A.π.symm (⊤,q))).val ↔ t ∈ (iota q).val := by
    simp only [iota,mem_regularize]
    constructor
    · intro H z hz
      obtain ⟨r,hr,hr'⟩ := H (A.π.symm (p,z)) (A.π.symm.monotone ⟨le_rfl,hz⟩)
      have h := A.π.monotone hr
      have h' := A.π.monotone hr'
      rw [A.π.apply_symm_apply] at h h'
      exact ⟨_,h.2,h'.2⟩
    · intro H r hr
      have ht := A.π.monotone hr
      rw [A.π.apply_symm_apply] at ht
      obtain ⟨z,hz,hq⟩ := H _ ht.2
      exact ⟨A.π.symm ((A.π r).1,z),by
        apply A.π.le_iff_le.1; rw [A.π.apply_symm_apply]; exact ⟨le_rfl,hz⟩,
        A.π.symm.monotone ⟨le_top,hq⟩⟩
  have h : A.sectionLower (iota (A.π.symm (⊤,q))).val = (iota q).val := by
    apply SetLike.ext; intro t
    exact ⟨fun ⟨p,_,ht⟩ => (row p t).1 ht,fun ht => ⟨⊤,A.generic.top_mem A.pP,(row ⊤ t).2 ht⟩⟩
  apply Heyting.Regular.coe_injective
  change (Heyting.Regular.toRegular (A.sectionLower _)).val = _
  rw [h]; exact (iota q).prop.eq

private theorem preimageTags_code (f : κ.ord.toType → P) :
    ((SeedSystem.preimageTags f).toName (vertex κ)).code A.w =
      preimageCode A.w (kappaSet κ) (graph (vertex κ) (A.w ∘ f)) := by
  apply ZFSet.ext; intro z
  change z ∈ ZFSet.range _ ↔ _
  rw [ZFSet.mem_range,mem_preimageCode]
  constructor
  · rintro ⟨⟨⟨x,p⟩,hp⟩,rfl⟩
    obtain rfl : f x = p := hp
    exact ⟨vertex κ x,mem_subsetCode.2 ⟨x,trivial,rfl⟩,by rw [valueAt_graph ordinalValue_injective]; rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,_,rfl⟩ := mem_subsetCode.1 hx
    exact ⟨⟨(i,f i),rfl⟩,by rw [valueAt_graph ordinalValue_injective]; rfl⟩

/-- Lemma 5.3(3). The name with tags (check ξ,f ξ) represents the tail condition q. -/
theorem principal {U : NormalMUltrafilter M (vertex κ)} (N₀ : TransitiveUltrapower U)
    (hj : ∀ x : M, (A.j x).1 = N₀.j A.ground.separationReplacement
      (show ZFSet.range (vertex κ) ∈ M from (range_eq_subsetCode _).symm ▸ A.kappa_mem) x.1 x.2)
    (q : Q) : ∃ a : A.algebra, A.seedValue a = iota q := by
  let c := A.π.symm (⊤,q)
  let hK : ZFSet.range (vertex κ) ∈ M := (range_eq_subsetCode _).symm ▸ A.kappa_mem
  have hp : A.r c ∈ N₀.j A.ground.separationReplacement hK (ZFSet.range A.w) A.poset.carrier := by
    rw [← hj ⟨_,A.poset.carrier⟩,A.carrier_eq]
    exact ZFSet.mem_range.2 ⟨_,rfl⟩
  obtain ⟨f,hf,hev⟩ := N₀.represent_mem A.ground.separationReplacement hK A.w ⊤ A.poset.carrier hp
  let F : M := ⟨_,hf⟩
  let d : M := ⟨_,A.kappa_mem⟩
  let τ₀ := (SeedSystem.preimageTags f).toName (vertex κ)
  have hc := A.preimageTags_code f
  have hτ : τ₀.code A.w ∈ M := hc.symm ▸ A.ground.preimageCode_mem A.w (A.poset.conditions ⊤) d F
  let τ : internalNames M A.w := ⟨τ₀,hτ⟩
  let X := {x | f x ∈ A.G}
  have hval : τ.1.val A.G = subsetCode (vertex κ) X := SeedSystem.eval_preimageTags f A.G (A.groundGeneric.top_mem A.poset)
  let a : A.algebra := ⟨X,show subsetCode (vertex κ) X ∈ A.W from ⟨τ.1,τ.2,hval⟩⟩
  let σ := A.imageName τ
  have htop : (A.j ⟨A.w ⊤,A.poset.conditions ⊤⟩).1 = A.r ⊤ := (A.condition_eq ⊤).trans (congrArg A.r (map_top A.π.symm))
  have eτ : (⟨τ.1.code A.w,τ.2⟩ : M) = ⟨_,A.ground.preimageCode_mem A.w (A.poset.conditions ⊤) d F⟩ := Subtype.ext hc
  have hσ : σ.1.code A.r = preimageCode A.r (A.j d).1 (A.j F).1 := (A.imageName_code τ).trans
    ((congrArg (fun x : M => (A.j x).1) eτ).trans (map_preimageCode A.ground A.model A.j A.w A.r _ htop d F))
  have he := memValue_preimage A.hr σ.1 hσ A.moved c (show valueAt (A.j F).1 (kappaSet κ) = A.r c by rw [hj]; exact hev)
  obtain ⟨p,hp,H⟩ := A.eq_names (nameOfValue (A.subsetVal a)) τ ((val_nameOfValue _).trans hval.symm)
  refine ⟨a,((A.project_seed a).symm.trans (A.project_agree hp (E := (memValue (check (kappaSet κ)) σ.1).val)
    (fun s hs => ⟨Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_mono hs H),
      Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_symm (Name.forcesEq_mono hs H))⟩))).trans ?_⟩
  rw [he]; exact A.project_tail q

end
end Forcing.BooleanLift
