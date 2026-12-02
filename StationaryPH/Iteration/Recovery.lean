import StationaryPH.Iteration.DenseRelation
import StationaryPH.Iteration.ChosenFirstLift

namespace Forcing.DenseIso
open Set Extraction.InternalSets Forcing.SetFormula
universe u
private theorem pullGraph_mem {P Q R : Type u} [Preorder P] [Preorder Q] [Preorder R] {M : Set ZFSet.{u}}
    (W : ZFCMinus M) {w : P → ZFSet.{u}} {v : Q → ZFSet.{u}} {z : R → ZFSet.{u}}
    (hv : Function.Injective v) {A : Set P} {B : Set Q} (e : A ≃o B) (j : R ≃o Q)
    (he : code w v e ∈ M) (hj : graph z (v ∘ j) ∈ M) :
    graph (w ∘ Subtype.val) (fun a : A => z (j.symm (e a).1)) ∈ M := by
  let b (i : A) := ZFSet.pair (w i.1) (v (e i).1)
  let x := Term.input (v := b) (W := M)
  have rec (i : A) : inverseValueAt (graph z (v ∘ j)) (v (e i).1) = z (j.symm (e i).1) := by
    simpa only [Function.comp_apply,j.apply_symm_apply] using inverseValueAt_graph (v := z) (hv.comp j.injective) (j.symm (e i).1)
  simpa only [b,firstCoord_pair,secondCoord_pair,rec] using W.termImage_mem (show ZFSet.range b ∈ _ from he) (x.first.pair ((Term.param hj).inv x.second))
end Forcing.DenseIso

namespace Threading.Material
open Set Cardinal Extraction.InternalSets Forcing Forcing.SetFormula
universe u
noncomputable section
variable {κ ν : Cardinal.{u}} {M N V : Set ZFSet.{u}} (E : Levy.Embedding ν κ M N)
variable {A Y : Type u} [AddCommGroup A]
private abbrev K (κ : Cardinal.{u}) := κ.ord.toType
private abbrev w (c : A ↪ ZFSet.{u}) := Approx.code (entryCoding (K := K κ) c)
abbrev PairedProduct (κ : Cardinal.{u}) (A : Type u) [AddCommGroup A] (C Q : Type u) := (Paired κ.ord.toType A × C) × Q
abbrev pairedProductCode (c : A ↪ ZFSet.{u}) := prodCode (prodCode (pairedCode (K := K κ) c) E.tailCut.P.code) E.tailCut.Q.code

def auxiliaryValue {r : Set (Approx (K κ) A)} (high : ∀ a, ∃ p ∈ r, a ≤ p.height)
    (dir : DirectedOn (· ≥ ·) r) (up : IsUpperSet r) (s : AuxiliaryOrder E high) :
    PairedProduct κ A E.tailCut.P.Condition E.tailCut.Q.Condition := ((ofThread high dir up s.1.1,s.1.2),s.2)

def auxiliaryRead [OrderBot (K κ)] {r : Set (Approx (K κ) A)} (high : ∀ a, ∃ p ∈ r, a ≤ p.height)
    (dir : DirectedOn (· ≥ ·) r) (up : IsUpperSet r)
    (a : SubsetName (PairedProduct κ A E.tailCut.P.Condition E.tailCut.Q.Condition) Y) (y : Y → ZFSet.{u}) :
    Name (AuxiliaryOrder E high) := SubsetName.toName {i : Y × AuxiliaryOrder E high | ∃ b, (i.1,b) ∈ a ∧ auxiliaryValue E high dir up i.2 ≤ b} y

set_option maxHeartbeats 1400000 in
/-- Every nice name on the paired product whose incidence relation is in N[G] gives a set in N[K]. -/
theorem auxiliaryRead_mem [OrderBot (K κ)] [NoMaxOrder (K κ)] [Small.{u} N]
    (v : ZFCMinus V) (nV : N ⊆ V) {G : Set E.cut.P.Condition} (gV : GenericOver V E.cut.P.code G)
    (gM : GenericOver M E.cut.P.code G) (c : A ↪ ZFSet.{u}) (d : ZFSet.range c ∈ extension N E.cut.P.code G)
    (rc : ZFSet.range (w (κ := κ) c) ∈ extension N E.cut.P.code G)
    {r : Set (Approx (K κ) A)} (g : GenericOver (extension V E.cut.P.code G) (w c) r)
    (high : ∀ a, ∃ p ∈ r, a ≤ p.height)
    {F : Set (Paired (K κ) A × E.tailCut.P.Condition)} {B : Set E.tailCut.P.Condition} (e : F ≃o B)
    (ds : ∀ p, ∃ q ∈ F, q ≤ p) (db : ∀ p, ∃ q ∈ B, q ≤ p)
    (em : DenseIso.code (prodCode (pairedCode c) E.tailCut.P.code) E.tailCut.P.code e ∈ extension N E.cut.P.code G)
    (a : SubsetName (PairedProduct κ A E.tailCut.P.Condition E.tailCut.Q.Condition) Y) (y : Y → ZFSet.{u})
    (ha : tagRelation (pairedProductCode E c) y a ∈ extension N E.cut.P.code G) (s : AuxiliaryOrder E high) :
    let incl : extension N E.cut.P.code G ⊆ extension V E.cut.P.code G := fun _ ⟨τ,hτ,eq⟩ => ⟨τ,nV hτ,eq⟩
    let H := namedQuotient E v nV gV c (incl d) (incl rc) g high e ds db (incl em)
    let J := (E.booleanLift gM (gV.of_subset nV)).toPartialProduct.namedProduct H
    (auxiliaryRead E high g.dir g.up a y).ForcesMem J.model s := by
  intro incl H J
  let gN := gV.of_subset nV
  let NG := E.targetP.extension_zfc E.target E.cut.P.code_injective gN
  let pV := E.targetP.of_subset nV
  let VG := pV.extension_zfc v E.cut.P.code_injective gV
  have sub := ground_subset_extension E.target (E.targetP.conditions ⊤) (gN.top_mem E.targetP)
  have car := paired_range_mem c NG (sub E.cut.middle_mem) d rc
  let D : PosetIn (extension N E.cut.P.code G) (pairedCode (K := K κ) c) :=
    ⟨fun p => NG.transitive car (ZFSet.mem_range.2 ⟨p,rfl⟩),car,paired_order_mem c NG car⟩
  have qr := (E.cut.factors_mem (E.image_ground ▸ (E.j ⟨_,E.ground_mem⟩).2)).2
  have qr' := E.tailCut.factors_mem qr
  let cp := E.tailCut.P.posetIn NG (sub qr'.1)
  let qp := E.tailCut.Q.posetIn NG (sub qr'.2)
  let src := posetIn_prod NG (posetIn_prod NG D cp) qp
  let names := pairedProductName c high VG (incl rc) (D.of_subset incl) (cp.of_subset incl) (qp.of_subset incl) E.tailCut.P.code_injective E.tailCut.Q.code_injective g
  let er := DenseIso.prodRight e (R := E.tailCut.Q.Condition)
  let u := pairedProductCode E c
  let z := prodCode E.tailCut.P.code E.tailCut.Q.code
  have ei : DenseIso.code u z er ∈ extension N E.cut.P.code G := DenseIso.prodRight_mem NG e em qp.carrier
  have ez := DenseIso.domain_mem NG er ei
  have ug := prodCode_injective (prodCode_injective (pairedCode_injective (K := K κ) c) E.tailCut.P.code_injective) E.tailCut.Q.code_injective
  have zg := prodCode_injective E.tailCut.P.code_injective E.tailCut.Q.code_injective
  let f (i : F ×ˢ (univ : Set E.tailCut.Q.Condition)) := E.tailCut.iso.symm (er i).1
  have fmap : graph (u ∘ Subtype.val) (E.cut.Q.code ∘ f) ∈ extension N E.cut.P.code G :=
    DenseIso.pullGraph_mem NG zg er E.tailCut.iso ei (sub (E.tailCut.iso_graph_mem qr))
  have mf (s : AuxiliaryOrder E high) (i : F ×ˢ (univ : Set E.tailCut.Q.Condition)) : H.mem s (f i) ↔ names.mem s i.1 := by
    change (∃ k, names.mem s (Subtype.val k) ∧ (er k).1 ≤ E.tailCut.iso (E.tailCut.iso.symm (er i).1)) ↔ _
    rw [E.tailCut.iso.apply_symm_apply]
    exact ⟨fun ⟨k,hk,he⟩ => names.up (show k ≤ i from er.le_iff_le.1 he) hk,fun h => ⟨i,h,le_rfl⟩⟩
  let L := E.booleanLift gM gN
  have ax : L.r ∘ (fun p => L.π.symm (p,⊤)) = L.w := by
    funext p; change E.cut.R.code (E.cut.join (p,⊤)) = E.cut.P.code p
    rw [E.cut.code_join,E.cut.Q.code_top]; apply ZFSet.ext; intro b; simp [ZFSet.mem_union]
  exact L.toPartialProduct.readName_in_product ax H names VG (src.of_subset incl) ug (incl ez) (DenseIso.product_dense ds)
    f mf fmap src.order a y ha s

end
end Threading.Material
