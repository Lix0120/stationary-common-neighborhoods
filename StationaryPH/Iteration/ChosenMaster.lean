import StationaryPH.Iteration.RecoveredMaster

namespace Threading.Material.AuxiliaryModel
open Set Cardinal FirstOrder Extraction Extraction.InternalSets Forcing Forcing.SetFormula
universe u
noncomputable section
variable {ν κ : Cardinal.{u}} {V N : Set ZFSet.{u}} {B : Levy.WeakCompactModel V κ}
variable {E : Levy.Embedding ν κ B.carrier.toSet N} {G : Set E.cut.P.Condition}
variable {A : Type u} [AddCommGroup A] [Countable A] {c : A ↪ ZFSet.{u}}
variable {r : Set (Approx κ.ord.toType A)} {x : ZFSet.{u}}
private abbrev w := Approx.code (entryCoding (K := κ.ord.toType) c)

/-- The first forced lift, the filter r, and the two parts of the master condition in N[K]. -/
theorem first_lift_with_master_name (a : AuxiliaryModel V ν κ B N E.cut.P G c r x) (v : ZFCMinus V)
    (hk : Levy.ordinalSet κ ∈ V) (hn : ν.IsRegular) (hu : ℵ₁ ≤ ν) :
    letI := Cardinal.toTypeOrderBot (aleph0_pos.trans_le (E.infinite.trans E.lt.le)).ne'
    letI := Cardinal.noMaxOrder (E.infinite.trans E.lt.le)
    letI := a.small_target
    ∃ high : ∀ i, ∃ p ∈ r, i ≤ p.height,
      ClosedBelow (ℵ₁ : Cardinal.{u}) (Set.univ : Set (AuxiliaryOrder E high)) ∧
      ∃ (J : GenericFilterName N E.cut.R.code (AuxiliaryOrder E high))
        (j : ForcedEmbedding (extension B.carrier.toSet E.cut.P.code G) κ (AuxiliaryOrder E high) ⊤),
        j.target = J.model ∧ (∀ z, (j.image z).1 = J.eval ((E.booleanLift a.generic_source a.generic_target).name z).1) ∧
        (∀ z : B.carrier.toSet, (j.image ⟨z.1,ground_subset_extension E.source (E.sourceP.conditions ⊤) (a.generic_source.top_mem E.sourceP) z.2⟩).1.ForcesEq (check (E.j z).1) ⊤) ∧
        (check (subsetCode (w (c := c)) r)).ForcesMem j.target ⊤ ∧
        (check (subsetCode (w (c := c)) r).sUnion).ForcesMem j.target ⊤ ∧
        (lastName E c high).ForcesMem j.target ⊤ ∧
        (masterName E c high a.generic_approx.dir a.generic_approx.up).ForcesMem j.target ⊤ := by
  letI := Cardinal.toTypeOrderBot (aleph0_pos.trans_le (E.infinite.trans E.lt.le)).ne'
  letI := Cardinal.noMaxOrder (E.infinite.trans E.lt.le)
  letI := a.small_target
  let p := E.targetP.of_subset a.target_ground
  let VG := p.extension_zfc v E.cut.P.code_injective a.generic_ground
  have sub := ground_subset_extension v (p.conditions ⊤) (a.generic_ground.top_mem p)
  have inc : extension B.carrier.toSet E.cut.P.code G ⊆ extension V E.cut.P.code G :=
    fun _ ⟨τ,hτ,he⟩ => ⟨τ,v.transitive B.mem_ground hτ,he⟩
  have inN := E.source_subset_target v hk B.inclusion B.inclusion_val
  have incN : extension B.carrier.toSet E.cut.P.code G ⊆ extension N E.cut.P.code G := fun _ ⟨τ,hτ,he⟩ => ⟨τ,inN hτ,he⟩
  let L := E.booleanLift a.generic_source a.generic_target
  let high := approximation_heights c VG (sub hk) (inc a.approximations.carrier) a.generic_approx
  have reg := a.successor ▸ isRegular_succ hn.1
  have closed := auxiliary_closed E hn hu reg a.target_closed (genericTwo_coherent high a.generic_approx.dir)
  obtain ⟨pos,F,Y,e,ds,db,em⟩ := a.dense_isomorphism v hk hn
  let H := namedQuotient E v a.target_ground a.generic_ground c (inc a.coefficients) (inc a.approximations.carrier) a.generic_approx high e ds db (inc em)
  let J := L.toPartialProduct.namedProduct H
  obtain ⟨j,model,img,ground⟩ := named_first_lift E v a.target_ground a.generic_ground a.generic_source c (inc a.coefficients)
    (inc a.approximations.carrier) a.generic_approx high e ds db (inc em)
  have reads : ReadsIn E c high a.generic_approx.dir a.generic_approx.up (W := extension N E.cut.P.code G) J.model := by
    intro Z z δ hz s
    exact auxiliaryRead_mem E v a.target_ground a.generic_ground a.generic_source c (incN a.coefficients) (incN a.approximations.carrier)
      a.generic_approx high e ds db (incN em) z δ hz s
  let NG := E.targetP.extension_zfc E.target E.cut.P.code_injective a.generic_target
  have groundN := ground_subset_extension E.target (E.targetP.conditions ⊤) (a.generic_target.top_mem E.targetP)
  have qr := (E.cut.factors_mem (E.image_ground ▸ (E.j ⟨_,E.ground_mem⟩).2)).2
  have car := (posetIn_prod NG (pos.of_subset incN) (E.tailCut.Q.posetIn NG (groundN (E.tailCut.factors_mem qr).2))).carrier
  refine ⟨high,closed,J,j,model,img,ground,?_⟩
  rw [model]
  exact ⟨check_approxFilter_in_model E c high a.generic_approx.dir a.generic_approx.up NG car (incN a.approximations.carrier) J.model reads ⊤,
    oldName_in_model E c high a.generic_approx.dir a.generic_approx.up NG car J.model reads ⊤,
    lastName_in_model E c high a.generic_approx.dir a.generic_approx.up NG car J.model reads ⊤,
    masterName_in_model E c high a.generic_approx.dir a.generic_approx.up NG car J.model reads ⊤⟩

end
end Threading.Material.AuxiliaryModel
