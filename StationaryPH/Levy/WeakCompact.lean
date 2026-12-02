import StationaryPH.Levy.RamseyExtension
import StationaryPH.Levy.CardinalArithmetic
import StationaryPH.Forcing.LiftedColors
import StationaryPH.Forcing.HereditaryReflection

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction Extraction.InternalSets
universe u
noncomputable section
variable {V M : Set ZFSet.{u}} {ν κ Λ : Cardinal.{u}}

/-- Lemmas 2.5, 3.4 and 3.5 for the Lévy product lift. All ambient clubs have codes in V[G]. -/
theorem stationaryPattern_of_ultrapower (v : ZFCMinus V) (m : ZFCMinus M) [Small.{u} M]
    (hk : kappaSet κ ∈ M) (U : NormalMUltrafilter M (vertex κ)) (wf : WellFounded U.rel)
    (inV : target (normalUltrapower m hk U wf) ⊆ V) (hκ : κ.IsRegular) (hν : ν.IsRegular)
    (hL : ℵ₀ ≤ Λ) (hl : Λ < ν) (hlt : ν < κ)
    (hP : Embedding.ground (ν := ν) (κ := κ) ∈ M) (cl : ClosedSequences M (Order.succ Λ))
    (j : M ↪ₑ[setLanguage] hereditarySets V κ.ord.toType) (incl : ∀ a, (j a).1 = a.1)
    (hpow : ∀ θ, ℵ₀ ≤ θ → θ < κ → θ ^< Λ < κ) :
    let E := ofUltrapower m hk U wf hν.1 hlt hP
    ∀ (G : Set E.cut.P.Condition), GenericOver V E.cut.P.code G →
    (∀ C : Set κ.ord.toType, IsClub C → subsetCode (vertex κ) C ∈ extension V E.cut.P.code G) →
    ∀ c : PairColoring κ.ord.toType Λ.ord.toType,
    Coding.coloringGraphWith (vertex κ) (vertex Λ) c ∈ extension M E.cut.P.code G →
      ∃ (B : Set κ.ord.toType) (i : Λ.ord.toType), StationaryPattern c i B := by
  intro E G gen clubs c hc
  let N₀ := normalUltrapower m hk U wf
  have hΛ := hl.trans hlt
  have small := Order.succ_le_of_lt hl
  have memH {x : ZFSet.{u}} (hx : x ∈ M) : x ∈ hereditarySets V κ.ord.toType := by
    have hs := (j ⟨x,hx⟩).2
    rwa [incl] at hs
  have sub : M ⊆ V := fun _ hx => hereditarySets_subset v (memH hx)
  have kV := sub E.kappa_mem
  have gM : GenericOver M E.cut.P.code G := ⟨gen.up,gen.dir,fun T hT => gen.meets T (sub hT)⟩
  have gN : GenericOver (target N₀) E.cut.P.code G := ⟨gen.up,gen.dir,fun T hT => gen.meets T (inV hT)⟩
  let A := E.booleanLift gM gN
  have hQ : InternallyClosed (target N₀) E.cut.Q.code (Order.succ Λ) := fun δ hz hd =>
    internallyClosed E.target hν _ _ δ hz (hd.trans_le (ord_le_ord.2 small))
  obtain ⟨hW,hcl⟩ := A.closure_of_closed N₀ rfl (small.trans hlt.le) cl hQ
  have poset := E.cut.P.posetIn v (sub (E.lower_eq_ground.symm ▸ hP))
  have hh : Hereditary V (vertex κ) (ZFSet.range E.cut.P.code) := memH E.sourceP.carrier
  obtain ⟨j',hj'⟩ := elementary_hereditary_extension hκ.1 v m E.cut.P.code_injective poset E.sourceP
    kV hh j incl gen
  have wm := poset.extension_zfc v E.cut.P.code_injective gen
  have kw := ground_subset_extension v (poset.conditions ⊤) (gen.top_mem poset) kV
  apply A.stationaryPattern_of_stationary hΛ c hc hκ hL hW _ hpow hcl
  intro S hS hs C hC
  have st := (stationaryOver_iff A.modelW.transitive (hereditary_model wm hκ.1 kw).transitive j'
    hS A.kappaW (hj' _) (hj' _)).1 hs
  apply st C _ hC
  apply hereditary_of_subset wm (hereditary_carrier wm hκ.1 kw) (clubs C hC)
  rintro z hz; obtain ⟨i,_,rfl⟩ := mem_subsetCode.1 hz
  exact ZFSet.mem_range.2 ⟨i,rfl⟩

end
end Levy
