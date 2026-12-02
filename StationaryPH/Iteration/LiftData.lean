import StationaryPH.Iteration.ProductLift

namespace Threading.Material
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
open scoped InitialSeg
universe u
noncomputable section
variable {κ ν : Cardinal.{u}} {M N V : Set ZFSet.{u}} (E : Levy.Embedding ν κ M N)
variable {A : Type u} [AddCommGroup A]
private abbrev K (κ : Cardinal.{u}) := κ.ord.toType
private abbrev rcode (c : A ↪ ZFSet.{u}) := Approx.code (entryCoding (K := K κ) c)
private def coord : E.tailCut.P.Condition ↪ ZFSet.{u} := ⟨E.tailCut.P.code,E.tailCut.P.code_injective⟩

/-- The first lift, its critical point, and the codes of r and the last rows in N[K]. -/
theorem first_lift_data [OrderBot (K κ)]
    (v : ZFCMinus V) (hk : Levy.ordinalSet κ ∈ V)
    (inc : M ↪ₑ[setLanguage] hereditarySets V (K κ)) (hi : ∀ x, (inc x).1 = x.1)
    {G : Set E.cut.P.Condition} (gM : GenericOver M E.cut.P.code G) (gN : GenericOver N E.cut.P.code G)
    (c : A ↪ ZFSet.{u})
    {r : Set (Approx (K κ) A)} (gen : GenericOver (extension M E.cut.P.code G) (rcode c) r)
    (high : ∀ a, ∃ p ∈ r, a ≤ p.height) {T : Set (Thread (genericTwo r high))}
    (tu : IsUpperSet T) (th : ∀ a, ∃ t ∈ T, a ≤ t.height)
    {F₀ : Set (Paired (K κ) A × E.tailCut.P.Condition)} {F₁ : Set E.tailCut.P.Condition} (e : F₀ ≃o F₁)
    (eM : DenseIso.code (prodCode (pairedCode c) E.tailCut.P.code) E.tailCut.P.code e ∈ extension M E.cut.P.code G)
    (dense₀ : ∀ p, ∃ q ∈ F₀, q ≤ p) (dense₁ : ∀ p, ∃ q ∈ F₁, q ≤ p)
    (prod : PosetIn (extension M E.cut.P.code G) (prodCode (pairedCode (K := K κ) c) E.tailCut.P.code))
    (H : Set E.tailCut.P.Condition) (hn : H.Nonempty)
    (gProd : GenericOver (extension N E.cut.P.code G) (prodCode (pairedCode c) E.tailCut.P.code)
      (pairedFilter high gen.dir gen.up T ×ˢ H))
    (H' : Set E.tailCut.Q.Condition)
    (gH' : GenericOver (extension (extension N E.cut.P.code G) E.tailCut.P.code
      (DenseIso.image e (pairedFilter high gen.dir gen.up T ×ˢ H))) E.tailCut.Q.code H') :
    let C := DenseIso.image e (pairedFilter high gen.dir gen.up T ×ˢ H)
    let K' := E.productFilter G (E.tailFilter C H')
    let NK := extension N E.cut.R.code K'
    let f := Ordinal.principalSegToType (Order.lt_succ κ.ord)
    ∃ L : GenericLift E.j E.cut.P.code E.cut.R.code G K',
      (∀ x ∈ Levy.ordinalSet κ, Elementary.map L.embedding x = x) ∧
      Levy.ordinalSet κ ∈ Elementary.map L.embedding (Levy.ordinalSet κ) ∧
      subsetCode (rcode c) r ∈ NK ∧ subsetCode (lastCode f.orderIsoIio (entryCoding c)) T ∈ NK ∧ GenericOver N E.cut.R.code K'  := by
  let C := DenseIso.image e (pairedFilter high gen.dir gen.up T ×ˢ H)
  let Q := E.tailFilter C H'
  let KG := E.productFilter G Q
  have mN := E.source_subset_target v hk inc hi
  have mg_ng : extension M E.cut.P.code G ⊆ extension N E.cut.P.code G :=
    fun _ ⟨τ,ma,he⟩ => ⟨τ,mN ma,he⟩
  have ng := ground_subset_extension E.target (E.targetP.conditions ⊤) (gN.top_mem E.targetP)
  let NG := E.targetP.extension_zfc E.target E.cut.P.code_injective gN
  have qS := E.tailCut.factors_mem (E.cut.factors_mem (E.image_ground ▸ (E.j ⟨_,E.ground_mem⟩).2)).2
  have posC := E.tailCut.P.posetIn NG (ng qS.1)
  have posProd : PosetIn (extension N E.cut.P.code G) (prodCode (pairedCode (K := K κ) c) E.tailCut.P.code) :=
    ⟨fun p => mg_ng (prod.conditions p),mg_ng prod.carrier,mg_ng prod.order⟩
  have gC := DenseIso.generic NG posProd posC (prodCode_injective (pairedCode_injective c) E.tailCut.P.code_injective)
    E.tailCut.P.code_injective e (mg_ng eM) dense₀ dense₁ gProd
  have gQ := E.tailGeneric gN gC gH'
  let L := E.lift gM gN gQ
  have gKG := E.productGeneric gN gQ
  let NK := E.targetR.extension_zfc E.target E.cut.R.code_injective gKG
  obtain ⟨incl,_⟩ := E.lifted_models v hk inc hi gN gQ
  have posNK : PosetIn (extension N E.cut.R.code KG) (prodCode (pairedCode (K := K κ) c) E.tailCut.P.code) :=
    ⟨fun p => incl (prod.conditions p),incl prod.carrier,incl prod.order⟩
  have NGc := posC.extension_zfc NG E.tailCut.P.code_injective gC
  have qNext := E.tailCut.Q.posetIn NGc (ground_subset_extension NG (posC.conditions ⊤) (gC.top_mem posC) (ng qS.2))
  have hCmem := E.coordinate_filter_mem gKG
  rw [E.project_tailFilter G C H' ⟨⊤,gN.top_mem E.targetP⟩ ⟨⊤,gH'.top_mem qNext⟩] at hCmem
  let f := Ordinal.principalSegToType (Order.lt_succ κ.ord)
  obtain ⟨rN,tN⟩ := recover_filters c (coord E) (coord E) NG NK posProd posNK e (mg_ng eM) (incl eM)
    dense₀ f high gen.dir gen.up tu th H hn gProd hCmem
  have ground := ground_subset_extension E.source (E.sourceP.conditions ⊤) (gM.top_mem E.sourceP)
  have fix (x) (hx : x ∈ Levy.ordinalSet κ) := (E.lift_ground gM gN gQ ⟨x,E.source.transitive E.kappa_mem hx⟩).trans
    ((Elementary.map_val _ (E.source.transitive E.kappa_mem hx)).symm.trans (E.fixed x hx))
  have moved : Levy.ordinalSet κ ∈ (L.embedding ⟨_,ground E.kappa_mem⟩).1 := by
    rw [← Elementary.map_val _ (ground E.kappa_mem),E.lift_ground gM gN gQ ⟨_,E.kappa_mem⟩]
    exact E.moved
  exact ⟨L,fix,(Elementary.map_val _ (ground E.kappa_mem)).symm ▸ moved,rN,tN,gKG⟩

end
end Threading.Material
