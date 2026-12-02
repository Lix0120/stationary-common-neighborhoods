import StationaryPH.Iteration.Reconstruction
import StationaryPH.Levy.Stationary

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
variable {M N : Set ZFSet.{u}} {P Q R : Type u} [Preorder P] [Preorder Q] [Preorder R]
variable {w : P → ZFSet.{u}} {v : Q → ZFSet.{u}} {r : R → ZFSet.{u}}

theorem productFilter_mem (V : ZFCMinus M) (hw : Function.Injective r) (π : R ≃o P × Q)
    (hπ : graph r (prodCode w v ∘ π) ∈ M) (G : Set P) (H : Set Q)
    (h : subsetCode r {s | (π s).1 ∈ G ∧ (π s).2 ∈ H} ∈ M) : subsetCode (prodCode w v) (G ×ˢ H) ∈ M := by
  let S := {s : R | (π s).1 ∈ G ∧ (π s).2 ∈ H}
  let a (i : S) := r i.1
  have im := V.separationReplacement.image_mem (show ZFSet.range a ∈ M from h) (.app (.param hπ) .input)
  have eq : ZFSet.range (fun i : S => valueAt (graph r (prodCode w v ∘ π)) (a i)) = subsetCode (prodCode w v) (G ×ˢ H) := by
    ext z; rw [ZFSet.mem_range,mem_subsetCode]
    simp only [a,valueAt_graph hw,Function.comp_apply]
    exact ⟨fun ⟨i,he⟩ => ⟨π i.1,i.2,he⟩,
      fun ⟨i,hi,he⟩ => ⟨⟨π.symm i,by change (π (π.symm i)).1 ∈ G ∧ _; rw [π.apply_symm_apply]; exact hi⟩,by simpa using he⟩⟩
  exact eq ▸ im

omit [Preorder P] [Preorder Q] in
theorem snd_filter_mem (V : ZFCMinus M) {G : Set P} (H : Set Q) (hn : G.Nonempty)
    (h : subsetCode (prodCode w v) (G ×ˢ H) ∈ M) : subsetCode v H ∈ M := by
  let f (i : G ×ˢ H) := prodCode w v i.1
  have im := V.separationReplacement.image_mem (show ZFSet.range f ∈ M from h) (.second .input)
  have eq : ZFSet.range (fun i : G ×ˢ H => secondCoord (f i)) = subsetCode v H := by
    ext z; rw [ZFSet.mem_range,mem_subsetCode]
    constructor
    · rintro ⟨i,h⟩; exact ⟨_,i.2.2,(secondCoord_pair _ _).symm.trans h⟩
    · obtain ⟨p,hp⟩ := hn
      rintro ⟨q,hq,rfl⟩; exact ⟨⟨(p,q),hp,hq⟩,secondCoord_pair _ _⟩
  exact eq ▸ im

end Forcing.SetFormula

namespace Levy.Embedding
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V M N : Set ZFSet.{u}} {ν κ : Cardinal.{u}} (E : Embedding ν κ M N)

include E

/-- For every A ⊆ κ in M, A = j(A) ∩ κ. -/
theorem subset_mem_target (S : Set κ.ord.toType) (hs : subsetCode (vertex κ) S ∈ M) :
    subsetCode (vertex κ) S ∈ N := by
  let A : M := ⟨_,hs⟩
  have eq : subsetCode (vertex κ) S = (E.j A).1 ∩ ordinalSet κ := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_inter]
    have test (i : κ.ord.toType) : vertex κ i ∈ (E.j A).1 ↔ vertex κ i ∈ A.1 := by
      let p : M := ⟨vertex κ i,E.source.transitive E.kappa_mem (ZFSet.mem_range.2 ⟨i,rfl⟩)⟩
      let ρ : Fin 2 → M := ![p,A]
      have he : (E.j p).1 = vertex κ i := (Elementary.map_val _ p.2).symm.trans (E.fixed _ (ZFSet.mem_range.2 ⟨i,rfl⟩))
      have H := (realize_isMem (E.j ∘ ρ) 0 1).symm.trans ((E.j.map_formula _ ρ).trans (realize_isMem ρ 0 1))
      change (E.j p).1 ∈ (E.j A).1 ↔ vertex κ i ∈ A.1 at H
      rwa [he] at H
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_subsetCode.1 hz
      exact ⟨(test i).2 hz,ZFSet.mem_range.2 ⟨i,rfl⟩⟩
    · rintro ⟨hz,hk⟩; obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hk; exact (test i).1 hz
  exact eq ▸ inter_mem_model E.target.separationReplacement (E.j A).2 E.cut.middle_mem

/-- Every set of M is in N when M is elementary in H(κ⁺). -/
theorem source_subset_target (v : ZFCMinus V) (hk : ordinalSet κ ∈ V)
    (incl : M ↪ₑ[setLanguage] hereditarySets V κ.ord.toType) (hi : ∀ x, (incl x).1 = x.1) : M ⊆ N := by
  intro x hx
  have hu := E.infinite.trans E.lt.le
  have hh := hereditary_of_elementary v E.source hu hk E.kappa_mem incl hi ⟨x,hx⟩
  exact hereditarySets_subset E.target (transfer_hereditary_of_subsets E.source.separationReplacement E.target.separationReplacement
    (E.target.collapseClosed (vertex κ) ordinalValue_injective) ordinalValue_injective (OrdinalPairing.pairing hu).toEquiv
    (OrdinalPairing.graph_mem E.source hu E.kappa_mem) (OrdinalPairing.graph_mem E.target hu E.cut.middle_mem)
    E.subset_mem_target hh)

/-- The generic target N[K] contains M[G] and the filter on the quotient Q. -/
theorem lifted_models (v : ZFCMinus V) (hk : ordinalSet κ ∈ V) (incl : M ↪ₑ[setLanguage] hereditarySets V κ.ord.toType)
    (hi : ∀ x, (incl x).1 = x.1) {G : Set E.cut.P.Condition} {H : Set E.cut.Q.Condition}
    (gN : GenericOver N E.cut.P.code G) (h : GenericOver (extension N E.cut.P.code G) E.cut.Q.code H) :
    let NK := extension N E.cut.R.code (E.productFilter G H)
    extension M E.cut.P.code G ⊆ NK ∧ subsetCode E.cut.Q.code H ∈ NK := by
  let K := E.productFilter G H
  let NK := extension N E.cut.R.code K
  have gen := E.productGeneric gN h
  have V₀ := E.targetR.extension_zfc E.target E.cut.R.code_injective gen
  have gt := gen.top_mem E.targetR
  have sub := ground_subset_extension E.target (E.targetR.conditions ⊤) gt
  have ks : subsetCode E.cut.R.code K ∈ NK :=
    ⟨genericTags.toName E.cut.R.code,E.target.genericCode_mem _ (E.targetR.conditions ⊤) E.targetR.carrier,val_generic _ _ gt⟩
  have prod := productFilter_mem V₀ E.cut.R.code_injective E.cut.iso
    (sub (E.cut.iso_graph_mem (E.image_ground ▸ (E.j ⟨_,E.ground_mem⟩).2))) G H ks
  have ng := ground_subset_extension E.target (E.targetP.conditions ⊤) (gN.top_mem E.targetP)
  have qNG : PosetIn (extension N E.cut.P.code G) E.cut.Q.code :=
    ⟨fun q => ng (E.targetQ.conditions q),ng E.targetQ.carrier,ng E.targetQ.order⟩
  exact ⟨extension_subset_of_generic_mem V₀ ((E.source_subset_target v hk incl hi).trans sub) E.cut.P.code_injective
    (DenseIso.fst_mem V₀ G ⟨⊤,h.top_mem qNG⟩ prod),snd_filter_mem V₀ H ⟨⊤,gN.top_mem E.targetP⟩ prod⟩

end
end Levy.Embedding
