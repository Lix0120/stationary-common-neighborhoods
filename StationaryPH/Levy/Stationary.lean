import StationaryPH.Levy.Countable
import StationaryPH.Levy.Separative
import StationaryPH.Forcing.BooleanExtraction

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction Extraction.InternalSets
universe u
noncomputable section
variable {κ ν : Cardinal.{u}} {V M N : Set ZFSet.{u}}
local notation "Hκ" => hereditarySets V κ.ord.toType

/-- Every element of H(κ⁺) has a hereditary-size witness in H(κ⁺). -/
theorem hereditary_in_hereditary (model : ZFCMinus V) (hu : ℵ₀ ≤ κ)
    (hk : ordinalSet κ ∈ V) {x : ZFSet.{u}} (hx : x ∈ Hκ) : Hereditary Hκ (vertex κ) x := by
  obtain ⟨S,hS,f,hi,hg,hx,ht⟩ := hx
  have hκ := hereditary_carrier model hu hk
  have hs := hereditary_of_subset model hκ hS (fun _ hz => by
    obtain ⟨i,_,rfl⟩ := mem_subsetCode.1 hz
    exact ZFSet.mem_range.2 ⟨i,rfl⟩)
  let e : Enumeration V (vertex κ) f := ⟨Function.Embedding.subtype _,hg⟩
  have hf := e.hereditary_range model hu hk (fun i => ⟨S,hS,f,hi,hg,⟨i,rfl⟩,ht⟩)
  refine ⟨S,hs,f,hi,hereditary_of_subset model (hereditary_product model hu hk hκ hf) hg ?_,hx,ht⟩
  intro z hz
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hz
  exact ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_range.2 ⟨i.1,rfl⟩,ZFSet.mem_range.2 ⟨i,rfl⟩⟩

/-- If M ≺ H(κ⁺) and κ ∈ M, M computes that each of its sets has hereditary size ≤κ. -/
theorem hereditary_of_elementary (v : ZFCMinus V) (m : ZFCMinus M) (hu : ℵ₀ ≤ κ) (hk : ordinalSet κ ∈ V)
    (hd : ordinalSet κ ∈ M) (j : M ↪ₑ[setLanguage] Hκ) (incl : ∀ a, (j a).1 = a.1)
    (a : M) : Hereditary M (vertex κ) a.1 := by
  let env : Fin 2 → M := ![⟨_,hd⟩,a]
  let h := hereditary_model v hu hk
  have hd' : ((j ∘ env) 0).1 = ordinalSet κ := incl _
  have ht := (realize_isHereditary h (j ∘ env) 0 1 hd').2
    (hereditary_in_hereditary v hu hk (j (env 1)).2)
  exact (realize_isHereditary m env 0 1 rfl).1 ((j.map_formula _ env).1 ht)

/-- A generic filter over M is generic over N when M and N have the same subsets of κ
and the poset has hereditary size ≤κ in M. -/
theorem Embedding.generic_target (E : Embedding ν κ M N) {G : Set E.cut.P.Condition}
    (gen : GenericOver M E.cut.P.code G) (hP : Hereditary M (vertex κ) E.cut.P.carrier)
    (hs : SameSubsets (vertex κ) M N) : GenericOver N E.cut.P.code G := by
  have hu := E.infinite.trans E.lt.le
  have eqH := same_hereditary (v := vertex κ) E.source.separationReplacement E.target.separationReplacement
    (E.source.collapseClosed (vertex κ) ordinalValue_injective) (E.target.collapseClosed (vertex κ) ordinalValue_injective)
    ordinalValue_injective (OrdinalPairing.pairing hu).toEquiv (OrdinalPairing.graph_mem E.source hu E.kappa_mem)
    (OrdinalPairing.graph_mem E.target hu E.cut.middle_mem) hs
  refine ⟨gen.up,gen.dir,?_⟩
  intro T hT dense
  have sub : subsetCode E.cut.P.code T ⊆ E.cut.P.carrier := by
    intro z hz
    obtain ⟨p,_,rfl⟩ := mem_subsetCode.1 hz
    exact E.cut.P.code_mem p
  exact gen.meets T (hereditarySets_subset E.source ((eqH _).2
    (hereditary_of_subset E.target ((eqH _).1 hP) hT sub))) dense

/-- The stationary conclusion of Theorem 1.2 for a coloring in the extension of
the chosen weak κ-model. Weak amenability gives genericity over the ultrapower. -/
theorem stationary_of_closed_ultrapower (v : ZFCMinus V) (m : ZFCMinus M) [Small.{u} M]
    (hk : kappaSet κ ∈ M) (U : NormalMUltrafilter M (vertex κ)) (hU : U.WeaklyAmenable)
    (wf : WellFounded U.rel) (hreg : κ.IsRegular) (hν : ν.IsRegular) (hu : ℵ₀ < ν) (hlt : ν < κ)
    (hP : Embedding.ground (ν := ν) (κ := κ) ∈ M)
    (j : M ↪ₑ[setLanguage] Hκ) (incl : ∀ a, (j a).1 = a.1)
    (cl : ClosedSequences M ℵ₁) :
    let E := ofUltrapower m hk U wf hν.1 hlt hP
    ∀ (G : Set E.cut.P.Condition), GenericOver V E.cut.P.code G →
    ∀ c : PairColoring κ.ord.toType, Coding.coloringGraph (vertex κ) c ∈ extension M E.cut.P.code G →
      ∃ (i : ℕ) (X : Set κ.ord.toType), subsetCode (vertex κ) X ∈ extension V E.cut.P.code G ∧
        StationaryOver (extension V E.cut.P.code G) X ∧ ∀ F : Finset κ.ord.toType, ↑F ⊆ X →
          StationaryOver (extension V E.cut.P.code G) (gamma c i X F) := by
  intro E G gen c hc
  let N₀ := normalUltrapower m hk U wf
  have memH {x : ZFSet.{u}} (hx : x ∈ M) : x ∈ Hκ := by
    have hx' := (j ⟨x,hx⟩).2
    rwa [incl] at hx'
  have sub : M ⊆ V := fun _ hx => hereditarySets_subset v (memH hx)
  have kM := E.kappa_mem
  have kV := sub kM
  have hPM := hereditary_of_elementary v m (hu.le.trans hlt.le) kV kM j incl
    ⟨E.cut.P.carrier,E.lower_eq_ground.symm ▸ hP⟩
  have gM : GenericOver M E.cut.P.code G := ⟨gen.up,gen.dir,fun T hT => gen.meets T (sub hT)⟩
  have eqS := sameSubsets_of_weaklyAmenable m.separationReplacement kM N₀ hU
  have gN := E.generic_target gM hPM eqS
  let A := E.booleanLift gM gN
  have h1 : ℵ₁ ≤ ν := succ_aleph0 ▸ Order.succ_le_of_lt hu
  have hQ : InternallyClosed (target N₀) E.cut.Q.code ℵ₁ := fun δ hδ hd =>
    internallyClosed E.target hν _ _ δ hδ (hd.trans_le (ord_le_ord.2 h1))
  have pV := E.cut.P.posetIn v (sub (E.lower_eq_ground.symm ▸ hP))
  have hp : Hereditary M (vertex κ) (ZFSet.range A.w) := by
    change Hereditary M (vertex κ) (ZFSet.range E.cut.P.code); rwa [E.cut.P.range_code]
  exact A.stationary_extraction_of_closed N₀ rfl hU (fun _ => rfl) hp hreg aleph0_lt_aleph_one
    (h1.trans hlt.le) cl hQ E.separative_tail v pV gen kV (memH E.sourceP.carrier) j incl c hc

theorem stationary_of_ultrapower (v : ZFCMinus V) (m : ZFCMinus M) [Small.{u} M]
    (hk : kappaSet κ ∈ M) (U : NormalMUltrafilter M (vertex κ)) (hU : U.WeaklyAmenable)
    (wf : WellFounded U.rel) (hreg : κ.IsRegular) (hν : ν.IsRegular) (hu : ℵ₀ < ν) (hlt : ν < κ)
    (hP : Embedding.ground (ν := ν) (κ := κ) ∈ M)
    (j : M ↪ₑ[setLanguage] Hκ) (incl : ∀ a, (j a).1 = a.1)
    (hm : ClosedSequencesIn V M ℵ₁) (hn : NoNewSequences V ℵ₁) (hmV : ∃ a ∈ V, ∀ x ∈ M, x ∈ a) :
    let E := ofUltrapower m hk U wf hν.1 hlt hP
    ∀ (G : Set E.cut.P.Condition), GenericOver V E.cut.P.code G →
    ∀ c : PairColoring κ.ord.toType, Coding.coloringGraph (vertex κ) c ∈ extension M E.cut.P.code G →
      ∃ (i : ℕ) (X : Set κ.ord.toType), subsetCode (vertex κ) X ∈ extension V E.cut.P.code G ∧
        StationaryOver (extension V E.cut.P.code G) X ∧ ∀ F : Finset κ.ord.toType, ↑F ⊆ X →
          StationaryOver (extension V E.cut.P.code G) (gamma c i X F) :=
  stationary_of_closed_ultrapower v m hk U hU wf hreg hν hu hlt hP j incl (closedSequences_of_noNew hm hn hmV)

end
end Levy
