import StationaryPH.Iteration.NamedFirstLift

namespace Threading.Material.AuxiliaryModel
open Set Cardinal FirstOrder Extraction Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V N : Set ZFSet.{u}} {κ ν : Cardinal.{u}} {A : Type u} [AddCommGroup A] [Countable A]
variable {B : Levy.WeakCompactModel V κ} {E : Levy.Embedding ν κ B.carrier.toSet N}
variable {G : Set E.cut.P.Condition} {c : A ↪ ZFSet.{u}} {r : Set (Approx κ.ord.toType A)} {x : ZFSet.{u}}

/-- The first lift for the weak model selected in Lemma 7.4. All forcing names are in the ambient U. -/
theorem first_lift (a : AuxiliaryModel V ν κ B N E.cut.P G c r x) (v : ZFCMinus V) (hk : Levy.ordinalSet κ ∈ V)
    (hn : ν.IsRegular) (hu : ℵ₁ ≤ ν) :
    letI := Cardinal.toTypeOrderBot (aleph0_pos.trans_le (E.infinite.trans E.lt.le)).ne'
    letI := Cardinal.noMaxOrder (E.infinite.trans E.lt.le)
    letI := a.small_target
    ∃ high : ∀ i, ∃ p ∈ r, i ≤ p.height,
      ClosedBelow (ℵ₁ : Cardinal.{u}) (Set.univ : Set (AuxiliaryOrder E high)) ∧
      ∃ (F : Set (Paired κ.ord.toType A × E.tailCut.P.Condition)) (Y : Set E.tailCut.P.Condition) (e : F ≃o Y),
        DenseIso.code (prodCode (pairedCode c) E.tailCut.P.code) E.tailCut.P.code e ∈ extension B.carrier.toSet E.cut.P.code G ∧
        (∀ p, ∃ q ∈ F, q ≤ p) ∧ (∀ p, ∃ q ∈ Y, q ≤ p) ∧
        ∃ (J : GenericFilterName N E.cut.R.code (AuxiliaryOrder E high)) (j : ForcedEmbedding (extension B.carrier.toSet E.cut.P.code G) κ (AuxiliaryOrder E high) ⊤),
          j.target = J.model ∧ (∀ z, (j.image z).1 = J.eval ((E.booleanLift a.generic_source a.generic_target).name z).1) ∧
          ∀ z : B.carrier.toSet, (j.image ⟨z.1,ground_subset_extension E.source (E.sourceP.conditions ⊤) (a.generic_source.top_mem E.sourceP) z.2⟩).1.ForcesEq
            (check (E.j z).1) ⊤ := by
  letI := Cardinal.toTypeOrderBot (aleph0_pos.trans_le (E.infinite.trans E.lt.le)).ne'
  letI := Cardinal.noMaxOrder (E.infinite.trans E.lt.le)
  letI := a.small_target
  let p := E.targetP.of_subset a.target_ground
  let VG := p.extension_zfc v E.cut.P.code_injective a.generic_ground
  have sub := ground_subset_extension v (p.conditions ⊤) (a.generic_ground.top_mem p)
  have inc : extension B.carrier.toSet E.cut.P.code G ⊆ extension V E.cut.P.code G :=
    fun _ ⟨τ,hτ,he⟩ => ⟨τ,v.transitive B.mem_ground hτ,he⟩
  let high := approximation_heights c VG (sub hk) (inc a.approximations.carrier) a.generic_approx
  have reg := a.successor ▸ isRegular_succ hn.1
  have closed := auxiliary_closed E hn hu reg a.target_closed (genericTwo_coherent high a.generic_approx.dir)
  obtain ⟨_,F,Y,e,ds,db,em⟩ := a.dense_isomorphism v hk hn
  let H := namedQuotient E v a.target_ground a.generic_ground c (inc a.coefficients) (inc a.approximations.carrier) a.generic_approx high e ds db (inc em)
  let L := E.booleanLift a.generic_source a.generic_target
  let J := L.toPartialProduct.namedProduct H
  obtain ⟨j,model,img,ground⟩ := named_first_lift E v a.target_ground a.generic_ground a.generic_source c (inc a.coefficients)
    (inc a.approximations.carrier) a.generic_approx high e ds db (inc em)
  exact ⟨high,closed,F,Y,e,em,ds,db,J,j,model,img,ground⟩

end
end Threading.Material.AuxiliaryModel
