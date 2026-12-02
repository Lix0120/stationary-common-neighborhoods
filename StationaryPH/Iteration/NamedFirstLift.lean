import StationaryPH.Iteration.FilterNameLift
import StationaryPH.Iteration.FilterNameDenseProduct
import StationaryPH.Iteration.AuxiliaryClosure
import StationaryPH.Iteration.IntrinsicCollapseUltrapower

namespace Threading.Material
open Set Cardinal FirstOrder Extraction Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {κ ν : Cardinal.{u}} {M N V : Set ZFSet.{u}} (E : Levy.Embedding ν κ M N)
variable {A : Type u} [AddCommGroup A]
private abbrev K (κ : Cardinal.{u}) := κ.ord.toType
private abbrev w (c : A ↪ ZFSet.{u}) := Approx.code (entryCoding (K := K κ) c)

abbrev AuxiliaryOrder {r : Set (Approx (K κ) A)} (high : ∀ a, ∃ p ∈ r, a ≤ p.height) :=
  (Thread (genericTwo r high) × E.tailCut.P.Condition) × E.tailCut.Q.Condition

/-- The S₀-name for the quotient generic H. Equation (7.1) changes the C-coordinate. -/
def namedQuotient [OrderBot (K κ)] [NoMaxOrder (K κ)] (v : ZFCMinus V) (nV : N ⊆ V)
    {G : Set E.cut.P.Condition} (gV : GenericOver V E.cut.P.code G) (c : A ↪ ZFSet.{u})
    (d : ZFSet.range c ∈ extension V E.cut.P.code G) (rc : ZFSet.range (w (κ := κ) c) ∈ extension V E.cut.P.code G)
    {r : Set (Approx (K κ) A)} (g : GenericOver (extension V E.cut.P.code G) (w c) r)
    (high : ∀ a, ∃ p ∈ r, a ≤ p.height)
    {F : Set (Paired (K κ) A × E.tailCut.P.Condition)} {B : Set E.tailCut.P.Condition} (e : F ≃o B)
    (ds : ∀ p, ∃ q ∈ F, q ≤ p) (db : ∀ p, ∃ q ∈ B, q ≤ p)
    (em : DenseIso.code (prodCode (pairedCode c) E.tailCut.P.code) E.tailCut.P.code e ∈ extension V E.cut.P.code G) :
    GenericFilterName (extension N E.cut.P.code G) E.cut.Q.code (AuxiliaryOrder E high) := by
  let pV := E.targetP.of_subset nV
  let VG := pV.extension_zfc v E.cut.P.code_injective gV
  have sub := ground_subset_extension v (pV.conditions ⊤) (gV.top_mem pV)
  have hk := sub (nV E.cut.middle_mem)
  have car := paired_range_mem c VG hk d rc
  let D : PosetIn (extension V E.cut.P.code G) (pairedCode (K := K κ) c) :=
    ⟨fun p => VG.transitive car (ZFSet.mem_range.2 ⟨p,rfl⟩),car,paired_order_mem c VG car⟩
  have qr := (E.cut.factors_mem (E.image_ground ▸ (E.j ⟨_,E.ground_mem⟩).2)).2
  have qS := E.tailCut.factors_mem qr
  let cp := E.tailCut.P.posetIn VG (sub (nV qS.1))
  let qp := E.tailCut.Q.posetIn VG (sub (nV qS.2))
  let names := pairedProductName c high VG rc D cp qp E.tailCut.P.code_injective E.tailCut.Q.code_injective g
  let src := posetIn_prod VG (posetIn_prod VG D cp) qp
  let dst := posetIn_prod VG cp qp
  let byE := names.denseImage VG src dst (prodCode_injective (prodCode_injective (pairedCode_injective c) E.tailCut.P.code_injective) E.tailCut.Q.code_injective)
    (prodCode_injective E.tailCut.P.code_injective E.tailCut.Q.code_injective) (DenseIso.prodRight e) (DenseIso.prodRight_mem VG e em qp.carrier)
    (DenseIso.product_dense ds) (DenseIso.product_dense db)
  let H := byE.pullIso VG E.cut.Q.code_injective E.tailCut.iso (sub (nV (E.tailCut.iso_graph_mem qr)))
  exact H.restrict (fun _ ⟨τ,hτ,eq⟩ => ⟨τ,nV hτ,eq⟩)

/-- The first lift in Lemma 7.4, as a forcing assertion in U at the largest condition of S₀. -/
theorem named_first_lift [OrderBot (K κ)] [NoMaxOrder (K κ)] [Small.{u} N]
    (v : ZFCMinus V) (nV : N ⊆ V) {G : Set E.cut.P.Condition} (gV : GenericOver V E.cut.P.code G)
    (gM : GenericOver M E.cut.P.code G) (c : A ↪ ZFSet.{u})
    (d : ZFSet.range c ∈ extension V E.cut.P.code G) (rc : ZFSet.range (w (κ := κ) c) ∈ extension V E.cut.P.code G)
    {r : Set (Approx (K κ) A)} (g : GenericOver (extension V E.cut.P.code G) (w c) r)
    (high : ∀ a, ∃ p ∈ r, a ≤ p.height)
    {F : Set (Paired (K κ) A × E.tailCut.P.Condition)} {B : Set E.tailCut.P.Condition} (e : F ≃o B)
    (ds : ∀ p, ∃ q ∈ F, q ≤ p) (db : ∀ p, ∃ q ∈ B, q ≤ p)
    (em : DenseIso.code (prodCode (pairedCode c) E.tailCut.P.code) E.tailCut.P.code e ∈ extension V E.cut.P.code G) :
    let L := E.booleanLift gM (gV.of_subset nV)
    let H := namedQuotient E v nV gV c d rc g high e ds db em
    let J := L.toPartialProduct.namedProduct H
    ∃ j : ForcedEmbedding (extension M E.cut.P.code G) κ (AuxiliaryOrder E high) ⊤,
      j.target = J.model ∧ (∀ x, (j.image x).1 = J.eval (L.name x).1) ∧
      ∀ z : M, (j.image ⟨z.1,ground_subset_extension E.source (E.sourceP.conditions ⊤) (gM.top_mem E.sourceP) z.2⟩).1.ForcesEq
        (check (E.j z).1) ⊤ := by
  intro L H J
  have pos := E.targetQ.of_subset (ground_subset_extension E.target (E.targetP.conditions ⊤) ((gV.of_subset nV).top_mem E.targetP))
  have master (p : E.cut.P.Condition) (hp : p ∈ G) (s : AuxiliaryOrder E high) : ∃ t ≤ s, J.mem t (L.axis p) := by
    obtain ⟨t,ht,hm⟩ := H.dense_top pos s
    refine ⟨t,ht,?_⟩
    change (L.π (L.π.symm (p,⊤))).1 ∈ L.G ∧ H.mem t (L.π (L.π.symm (p,⊤))).2
    rw [L.π.apply_symm_apply]; exact ⟨hp,hm⟩
  exact ⟨L.liftByName J master,rfl,fun _ => rfl,L.liftByName_ground J master⟩

end
end Threading.Material
