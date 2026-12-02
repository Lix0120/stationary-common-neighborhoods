import StationaryPH.Forcing.EmbeddingColors

namespace Forcing
open Set Cardinal FirstOrder Extraction Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {κ Λ : Cardinal.{u}} {W : Set ZFSet.{u}} {Q : Type u} [Preorder Q] [OrderTop Q] {p : Q}

/-- The formula 〈{x,y},i〉 ∈ c for the graph on unordered pairs. -/
def colorAt : Fml (Fin 4) := exSets fun j a => exSets fun k z =>
  isUnorderedPair (k a) (k (j 1)) (k (j 2)) ⊓ isPair z (k a) (k (j 3)) ⊓ isMem z (k (j 0))

theorem realize_colorAt (hW : ZFCMinus W) (a : Fin 4 → W) :
    colorAt.Realize a ↔ ZFSet.pair ({(a 1).1,(a 2).1} : ZFSet) (a 3).1 ∈ (a 0).1 := by
  simp only [colorAt,realize_exSets,Language.Formula.realize_inf,realize_isUnorderedPair hW.transitive,
    realize_isPair hW.transitive,realize_isMem,extend,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨s,t,⟨hs,ht⟩,hm⟩; rw [hs] at ht; exact ht ▸ hm
  · intro h
    let s : W := ⟨_,hW.pair_mem (a 1).2 (a 2).2⟩
    exact ⟨s,⟨_,hW.pairCode_mem s.2 (a 3).2⟩,⟨rfl,rfl⟩,h⟩

namespace ForcedEmbedding

theorem assigned_iff_lifted (j : ForcedEmbedding W κ Q p) (hΛ : Λ < κ)
    (c : PairColoring κ.ord.toType Λ.ord.toType) (hc : Coding.coloringGraphWith (vertex κ) (vertex Λ) c ∈ W)
    (x : κ.ord.toType) (i : Λ.ord.toType) {q : Q} (hq : q ≤ p) :
    Descent.assigned (j.colorName hΛ c hc) q x i ↔ Holds j.T colorAt
      ![j.image ⟨_,hc⟩,j.checked x,j.seed,j.checked (Ordinal.principalSegToType (Cardinal.ord_lt_ord.2 hΛ) i)] q := by
  let e := Ordinal.principalSegToType (Cardinal.ord_lt_ord.2 hΛ)
  let z : Fin 5 → W := ![j.k,j.subsetVal (j.row hΛ c hc x i),⟨_,hc⟩,j.ord x,j.ord (e i)]
  let φ : Fml (Fin 5) := allIn 0 fun l y => (isMem y (l 1)).iff (colorAt.relabel ![l 2,l 3,y,l 4])
  have hφ : φ.Realize z := by
    rw [show φ = _ from rfl,realize_allIn j.source.transitive]; intro y hy
    obtain ⟨a,_,rfl⟩ := mem_subsetCode.1 hy
    rw [Language.Formula.realize_iff,realize_isMem,Language.Formula.realize_relabel,realize_colorAt j.source]
    change vertex κ a ∈ subsetCode (vertex κ) (neighbors c i x) ↔
      ZFSet.pair ({vertex κ x,vertex κ a} : ZFSet) (vertex κ (e i)) ∈ Coding.coloringGraphWith (vertex κ) (vertex Λ) c
    rw [show vertex κ (e i) = vertex Λ i from ordinalValue_principal e i,Coding.edge_iff ordinalValue_injective ordinalValue_injective,
      val_mem_subsetCode ordinalValue_injective]
  have H := holds_iff_at (((holds_allSets _ _ _).1 (j.elementary φ z hφ) j.seed) p le_rfl j.moved) hq
  rw [Descent.assigned_nameOfValues]
  apply H.trans
  let v : Fin 4 → Fin 5 ⊕ Unit := ![.inl 2,.inl 3,.inr (),.inl 4]
  apply (holds_relabel (T := j.T) colorAt v (addArg (j.image ∘ z) j.seed) q).trans
  apply forces_congr _ _ _ Fin.elim0 Fin.elim0 _ _ (fun a => a.elim0)
  intro a
  fin_cases a
  · exact Name.forcesEq_refl _ _
  · exact Name.forcesEq_mono hq (j.fixed x _)
  · exact Name.forcesEq_refl _ _
  · exact Name.forcesEq_mono hq (j.fixed (e i) _)

end ForcedEmbedding
end
end Forcing
