import StationaryPH.Levy.SmallPreservationValues
import StationaryPH.Forcing.OrdinalCover

namespace Levy
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {Λ : Cardinal.{u}} {P : Type u} [Preorder P] [OrderTop P]
variable {w : P → ZFSet.{u}} {G : Set P}

/-- The ground enumeration of M gives an enumeration of M[G] in V[G]. -/
theorem extension_enumeration {s S : ZFSet.{u}} (v : ZFCMinus V) (hs : s ∈ V)
    (m : ZFCMinus s.toSet) (hk : kappaSet Λ ∈ s.toSet)
    (index : Λ.ord.toType ≃ Shrink.{u} s.toSet)
    (hindex : graph (vertex Λ) (groundElement s ∘ index) ∈ V)
    (pV : PosetIn V w) (pM : PosetIn s.toSet w) (hw : Function.Injective w)
    (gen : GenericOver V w G) (hS : S ∈ extension V w G) (hEq : S.toSet = extension s.toSet w G) :
    ∃ f : Λ.ord.toType ≃ Shrink.{u} S.toSet,
      graph (vertex Λ) (groundElement S ∘ f) ∈ extension V w G := by
  let W := extension V w G
  have Wz := pV.extension_zfc v hw gen
  have ht := gen.top_mem pV
  have ground := ground_subset_extension v (pV.conditions ⊤) ht
  have groundM := ground_subset_extension m (pM.conditions ⊤) ht
  have kM : ordinalSet Λ ∈ s.toSet := by
    change ZFSet.range (vertex Λ) ∈ s.toSet
    rw [range_eq_subsetCode]; exact hk
  have kW : ordinalSet Λ ∈ W := ground (v.transitive hs kM)
  obtain ⟨ev,hev,eval⟩ := materialEvaluation v hs pV hw gen
  let labels := graph (vertex Λ) (groundElement s ∘ index)
  let val (a : Λ.ord.toType) := valueAt ev (valueAt labels (vertex Λ a))
  let g := graph (vertex Λ) val
  have hg : g ∈ W := Wz.termImage_mem (v := vertex Λ) kW
    (Term.pair .input (.app (.param hev) (.app (.param (ground hindex)) .input)))
  have cover (x) (hx : x ∈ S) : ∃ i ∈ ordinalSet Λ, ZFSet.pair i x ∈ g := by
    obtain ⟨τ,hτ,hval⟩ := (show x ∈ extension s.toSet w G from hEq ▸ (show x ∈ S.toSet from hx))
    let a := index.symm (equivShrink _ ⟨τ.code w,hτ⟩)
    refine ⟨vertex Λ a,ZFSet.mem_range.2 ⟨a,rfl⟩,pair_mem_graph.2 ⟨a,rfl,?_⟩⟩
    change valueAt ev (valueAt labels (vertex Λ a)) = x
    rw [show valueAt labels (vertex Λ a) = τ.code w by
      simp only [labels,valueAt_graph ordinalValue_injective,Function.comp_apply,a,
        Equiv.apply_symm_apply,groundElement,Equiv.symm_apply_apply]]
    exact (eval ⟨τ,hτ⟩).trans hval
  have functional (i x y) (hx : ZFSet.pair i x ∈ g) (hy : ZFSet.pair i y ∈ g) : x = y := by
    obtain ⟨a,rfl,rfl⟩ := pair_mem_graph.1 hx
    obtain ⟨b,hb,rfl⟩ := pair_mem_graph.1 hy
    rw [ordinalValue_injective hb]
  obtain ⟨o,hsub,ho,e,hgraph⟩ := Wz.toZFMinus.bounded_wellOrder_of_cover
    ⟨S,hS⟩ ⟨_,kW⟩ ⟨g,hg⟩ (ordinalSet_isOrdinal Λ) functional cover
  have lower : Λ ≤ size S := by
    rw [← size_ordinalSet Λ]
    apply size_mono
    intro z hz
    exact (show z ∈ S.toSet from hEq.symm ▸ groundM (m.transitive kM hz))
  have sizeEq : size o.1 = size S := mk_congr (((equivShrink _).symm.trans e).trans (equivShrink _))
  have eqK : o.1 = ordinalSet Λ := (ho.eq_or_mem_of_subset (ordinalSet_isOrdinal Λ) hsub).resolve_right
    (fun hh => (not_lt_of_ge lower (sizeEq ▸ size_lt_of_mem hh)))
  let d (a : Λ.ord.toType) : o.1.toSet := ⟨vertex Λ a,eqK.symm ▸ ZFSet.mem_range.2 ⟨a,rfl⟩⟩
  have dsur : Function.Surjective d := by
    rintro ⟨x,hx⟩
    obtain ⟨a,rfl⟩ := ZFSet.mem_range.1 (eqK ▸ hx)
    exact ⟨a,rfl⟩
  let d' := Equiv.ofBijective d ⟨fun _ _ he => ordinalValue_injective (congrArg Subtype.val he),dsur⟩
  let f := (d'.trans e).trans (equivShrink _)
  refine ⟨f,?_⟩
  have point (i) : groundElement S (f i) = (e (d i)).1 := by simp [f,d',groundElement]
  have heq : graph (vertex Λ) (groundElement S ∘ f) = graph (fun x : o.1.toSet => x.1) (fun x => (e x).1) := by
    apply ZFSet.ext; intro z; rw [graph,graph,ZFSet.mem_range,ZFSet.mem_range]
    constructor
    · rintro ⟨a,rfl⟩; exact ⟨d a,congrArg (ZFSet.pair _) (point a).symm⟩
    · rintro ⟨a,rfl⟩; obtain ⟨b,rfl⟩ := dsur a
      exact ⟨b,congrArg (ZFSet.pair _) (point b)⟩
  exact heq.symm ▸ hgraph

end
end Levy
