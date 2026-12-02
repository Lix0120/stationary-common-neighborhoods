import StationaryPH.Levy.GroundPower
import StationaryPH.Forcing.HereditaryExtension

namespace Levy
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {P K : Type u} [Preorder P] [OrderTop P]
variable {w : P → ZFSet.{u}} {G : Set P} {κ : Cardinal.{u}}

abbrev checkRectangle (v : K → ZFSet.{u}) (w : P → ZFSet.{u}) :=
  ZFSet.prod (ZFSet.range (fun i => (check (v i)).code w)) (ZFSet.range w)

/-- Each subset of a ground set in the extension has a nice name in the ground power set of the rectangle. -/
theorem exists_name_powerIn (m : ZFCMinus V) (p : PosetIn V w)
    (hw : Function.Injective w) (gen : GenericOver V w G)
    (v : K → ZFSet.{u}) (ha : ZFSet.range v ∈ V) :
    ∀ x ∈ powerIn (extension V w G) (ZFSet.range v), ∃ σ : Name P,
      σ.code w ∈ powerIn V (checkRectangle v w) ∧ σ.val G = x := by
  have ht := Forcing.SetFormula.GenericOver.top_mem gen p
  intro x hX
  obtain ⟨hx,τ,hτ,he⟩ := mem_powerIn.1 hX
  let σ := (niceRestriction τ v).toName v
  refine ⟨σ,mem_powerIn.2 ⟨?_,p.niceRestriction_mem m v ha τ hτ _ (p.definesForcing hw m _)⟩,?_⟩
  · intro z hz
    obtain ⟨⟨⟨a,q⟩,_⟩,rfl⟩ := ZFSet.mem_range.1 hz
    exact ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_range.2 ⟨a,rfl⟩,ZFSet.mem_range.2 ⟨q,rfl⟩⟩
  · have truth (i : K) : v i ∈ τ.val G ↔ ∃ q ∈ G, (check (v i)).ForcesMem τ q := by
      simpa only [val_check ht] using gen.atomic_mem_iff m.separationReplacement.toSetOperations
        (p.atomicDefinability m hw) (m.checkCode_mem w (p.conditions ⊤) (m.transitive ha (ZFSet.mem_range.2 ⟨i,rfl⟩))) hτ
    change ((niceRestriction τ v).toName v).val G = x
    rw [val_niceRestriction τ v G ht truth,he]
    exact ZFSet.ext (fun z => ZFSet.mem_inter.trans (and_iff_left_of_imp (fun hz => hx hz)))

/-- The nice names for subsets of a ground set give a bound by a ground power set. -/
theorem size_powerIn_extension_le (m : ZFCMinus V) (p : PosetIn V w)
    (hw : Function.Injective w) (gen : GenericOver V w G)
    (v : K → ZFSet.{u}) (ha : ZFSet.range v ∈ V) :
    size (powerIn (extension V w G) (ZFSet.range v)) ≤ size (powerIn V (checkRectangle v w)) := by
  let B := powerIn (extension V w G) (ZFSet.range v)
  let R := checkRectangle v w
  have rep (x : B.toSet) := exists_name_powerIn m p hw gen v ha x.1 x.2
  choose σ hσ he using rep
  let f (x : B.toSet) : (powerIn V R).toSet := ⟨(σ x).code w,hσ x⟩
  have inj : Function.Injective f := fun x y h => Subtype.ext
    ((he x).symm.trans ((Name.val_eq_of_code_eq w hw G (congrArg Subtype.val h)).trans (he y)))
  exact mk_le_of_injective ((equivShrink _).injective.comp (inj.comp (equivShrink _).symm.injective))

/-- The sections of an enumeration of the transitive hull give codes for all ground subsets of A. -/
theorem size_powerIn_le_of_hereditary (m : ZFCMinus V) (hd : ordinalSet κ ∈ V)
    {A : ZFSet.{u}} (hs : Hereditary V (vertex κ) A) :
    size (powerIn V A) ≤ size (powerIn V (ordinalSet κ)) := by
  obtain ⟨g,⟨i,hi,heg⟩,closed⟩ := (hereditary_iff_enumeratesHull m hd A).1 hs
  let code (x : (powerIn V A).toSet) : (powerIn V (ordinalSet κ)).toSet :=
    ⟨preimageAlong (ordinalSet κ) g.1 x.1,mem_powerIn.2 ⟨fun _ h => (mem_preimageAlong _ _ _ _).1 h |>.1,
      preimageAlong_mem_model m.separationReplacement hd g.2 (mem_powerIn.1 x.2).2⟩⟩
  have inj : Function.Injective code := by
    intro x y h
    apply Subtype.ext; apply ZFSet.ext; intro z
    by_cases hz : z ∈ A
    · obtain ⟨j,hj,hz'⟩ := closed i hi z (heg.symm ▸ hz)
      have test (s : (powerIn V A).toSet) : j ∈ (code s).1 ↔ z ∈ s.1 := by
        change j ∈ preimageAlong (ordinalSet κ) g.1 s.1 ↔ z ∈ s.1
        rw [mem_preimageAlong,hz',and_iff_right hj]
      rw [← test x,h,test]
    · exact ⟨fun hx => (hz ((mem_powerIn.1 x.2).1 hx)).elim,fun hy => (hz ((mem_powerIn.1 y.2).1 hy)).elim⟩
  exact mk_le_of_injective ((equivShrink _).injective.comp (inj.comp (equivShrink _).symm.injective))

/-- The first collapse in Corollary 8.4 preserves the size of the power set of κ.
The same equality holds for any forcing in the ground model's H(κ⁺). -/
theorem size_powerIn_extension_eq (m : ZFCMinus V) (p : PosetIn V w)
    (hw : Function.Injective w) (gen : GenericOver V w G)
    (hκ : ℵ₀ ≤ κ) (hd : ordinalSet κ ∈ V) (hp : Hereditary V (vertex κ) (ZFSet.range w)) :
    size (powerIn (extension V w G) (ordinalSet κ)) = size (powerIn V (ordinalSet κ)) := by
  letI : Infinite κ.ord.toType := Cardinal.infinite_iff.mpr (by simpa using hκ)
  have rect := checkRectangle_hereditary m w hd (OrdinalPairing.pairing hκ).toEquiv
    (OrdinalPairing.graph_mem m hκ hd) hp
  apply le_antisymm ((size_powerIn_extension_le m p hw gen (vertex κ) hd).trans
    (size_powerIn_le_of_hereditary m hd rect))
  apply size_mono; intro z hz
  obtain ⟨h,hm⟩ := mem_powerIn.1 hz
  exact mem_powerIn.2 ⟨h,ground_subset_extension m (p.conditions ⊤) (Forcing.SetFormula.GenericOver.top_mem gen p) hm⟩

end
end Levy
