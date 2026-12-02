import StationaryPH.Iteration.ProductValues
import StationaryPH.Iteration.AuxiliaryGenerics
import StationaryPH.Iteration.ProductLift

namespace Levy.Embedding
open Set Cardinal FirstOrder Threading Threading.Material Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {κ ν : Cardinal.{u}} {M N V : Set ZFSet.{u}} (E : Levy.Embedding ν κ M N)
variable {A : Type u} [AddCommGroup A]
private abbrev K (κ : Cardinal.{u}) := κ.ord.toType
private abbrev w (c : A ↪ ZFSet.{u}) := Approx.code (entryCoding (K := K κ) c)

/-- In Lemma 7.4, K is j(P)-generic over V, and U[h] = V[K]. -/
theorem auxiliary_values [OrderBot (K κ)] [NoMaxOrder (K κ)] (v : ZFCMinus V) (nV : N ⊆ V)
    {G : Set E.cut.P.Condition} (gV : GenericOver V E.cut.P.code G) (c : A ↪ ZFSet.{u})
    (d : ZFSet.range c ∈ extension V E.cut.P.code G) (rc : ZFSet.range (w (κ := κ) c) ∈ extension V E.cut.P.code G)
    {r : Set (Approx (K κ) A)} (g : GenericOver (extension V E.cut.P.code G) (w c) r) (high : ∀ a, ∃ p ∈ r, a ≤ p.height)
    {T : Set (Thread (genericTwo r high))} (t : GenericOver (extension (extension V E.cut.P.code G) (w c) r) (threadCode c high g.dir g.up) T)
    {H : Set E.tailCut.P.Condition} (h : GenericOver (extension (extension (extension V E.cut.P.code G) (w c) r) (threadCode c high g.dir g.up) T) E.tailCut.P.code H)
    {H' : Set E.tailCut.Q.Condition} (h' : GenericOver (extension (extension (extension (extension V E.cut.P.code G) (w c) r) (threadCode c high g.dir g.up) T) E.tailCut.P.code H) E.tailCut.Q.code H')
    {S : Set (Paired (K κ) A × E.tailCut.P.Condition)} {B : Set E.tailCut.P.Condition} (e : S ≃o B)
    (ds : ∀ p, ∃ q ∈ S, q ≤ p) (db : ∀ p, ∃ q ∈ B, q ≤ p)
    (em : DenseIso.code (prodCode (pairedCode c) E.tailCut.P.code) E.tailCut.P.code e ∈ extension V E.cut.P.code G) :
    let C := DenseIso.image e (pairedFilter high g.dir g.up T ×ˢ H)
    let J := E.productFilter G (E.tailFilter C H')
    GenericOver V E.cut.R.code J ∧ extension V E.cut.R.code J =
      extension (extension (extension (extension (extension V E.cut.P.code G) (w c) r) (threadCode c high g.dir g.up) T) E.tailCut.P.code H) E.tailCut.Q.code H' := by
  let P := E.targetP.of_subset nV
  let VG := P.extension_zfc v E.cut.P.code_injective gV
  have sub := ground_subset_extension v (P.conditions ⊤) (gV.top_mem P)
  have hk := sub (nV E.cut.middle_mem)
  have car := paired_range_mem c VG hk d rc
  let D : PosetIn (extension V E.cut.P.code G) (pairedCode (K := K κ) c) :=
    ⟨fun p => VG.transitive car (ZFSet.mem_range.2 ⟨p,rfl⟩),car,paired_order_mem c VG car⟩
  have kr := E.image_ground ▸ (E.j ⟨_,E.ground_mem⟩).2
  have qr := (E.cut.factors_mem kr).2
  have qS := E.tailCut.factors_mem qr
  let q := E.cut.Q.posetIn v (nV qr)
  let cp := E.tailCut.P.posetIn VG (sub (nV qS.1))
  let qp := E.tailCut.Q.posetIn VG (sub (nV qS.2))
  let gd := paired_generic c high g.dir g.up VG rc D g t
  have he := paired_extension c high VG hk rc D g t
  rw [he] at h h' ⊢
  let pair := gd.prod_filter VG D cp (pairedCode_injective c) E.tailCut.P.code_injective h
  have eq := gd.extension_prod VG D cp (pairedCode_injective c) E.tailCut.P.code_injective h
  let pd := posetIn_prod VG D cp
  have hp := prodCode_injective (pairedCode_injective (K := K κ) c) E.tailCut.P.code_injective
  have gc := DenseIso.generic VG pd cp hp E.tailCut.P.code_injective e em ds db pair
  have ec := DenseIso.extension_eq VG pd cp hp E.tailCut.P.code_injective e em ds db pair
  rw [← eq,ec] at h' ⊢
  obtain ⟨gq,eqQ⟩ := gc.factor_extension VG cp qp (q.of_subset sub) E.tailCut.P.code_injective E.tailCut.Q.code_injective
    E.cut.Q.code_injective E.tailCut.iso (sub (nV (E.tailCut.iso_graph_mem qr))) h'
  obtain ⟨gJ,eqJ⟩ := gV.factor_extension v P q (E.targetR.of_subset nV) E.cut.P.code_injective E.cut.Q.code_injective
    E.cut.R.code_injective E.cut.iso (nV (E.cut.iso_graph_mem kr)) gq
  exact ⟨gJ,eqJ.trans eqQ⟩

end
end Levy.Embedding
