import StationaryPH.Iteration.AuxiliaryLiftData
import StationaryPH.Iteration.ProductFactors

namespace Threading.Material
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
open scoped InitialSeg
universe u
noncomputable section
variable {κ ν : Cardinal.{u}} {M N V : Set ZFSet.{u}} (E : Levy.Embedding ν κ M N)
variable {A : Type u} [AddCommGroup A] [Countable A]
private abbrev K (κ : Cardinal.{u}) := κ.ord.toType
private abbrev w (c : A ↪ ZFSet.{u}) := Approx.code (entryCoding (K := K κ) c)

private theorem sub_extension {P : Type u} {s : P → ZFSet.{u}} {G : Set P} (h : M ⊆ V) : extension M s G ⊆ extension V s G :=
  fun _ ⟨t,ht,eq⟩ => ⟨t,h ht,eq⟩

set_option maxHeartbeats 1600000 in
/-- Lemma 7.4 for one generic filter on S₀ = (T(Φ) × C) × Q′. -/
theorem auxiliary_product_data [OrderBot (K κ)] [NoMaxOrder (K κ)] (v : ZFCMinus V) (hk : Levy.ordinalSet κ ∈ V)
    (hm : ν.IsRegular) (hr : κ.IsRegular) (pow : κ ^< κ ≤ κ)
    (inc : M ↪ₑ[setLanguage] hereditarySets V (K κ)) (hi : ∀ x, (inc x).1 = x.1)
    (nV : N ⊆ V) {G : Set E.cut.P.Condition} (gV : GenericOver V E.cut.P.code G)
    (Psmall : E.cut.P.carrier ∈ hereditarySets V (K κ))
    (c : A ↪ ZFSet.{u}) 
    (d : ZFSet.range c ∈ extension M E.cut.P.code G)
    (rc : ZFSet.range (w (κ := κ) c) ∈ extension M E.cut.P.code G)
    {r : Set (Approx (K κ) A)} (g : GenericOver (extension V E.cut.P.code G) (w c) r) :
    ∃ high : ∀ a, ∃ p ∈ r, a ≤ p.height,
    ∀ {F : Set ((Thread (genericTwo r high) × E.tailCut.P.Condition) × E.tailCut.Q.Condition)},
      GenericOver (extension (extension V E.cut.P.code G) (w c) r)
        (prodCode (prodCode (threadCode c high g.dir g.up) E.tailCut.P.code) E.tailCut.Q.code) F →
    let T := Prod.fst '' (Prod.fst '' F)
    let H := Prod.snd '' (Prod.fst '' F)
    let H' := Prod.snd '' F
    ∃ (S : Set (Paired (K κ) A × E.tailCut.P.Condition)) (B : Set E.tailCut.P.Condition) (e : S ≃o B),
      DenseIso.code (prodCode (pairedCode c) E.tailCut.P.code) E.tailCut.P.code e ∈ extension M E.cut.P.code G ∧
      (∀ p, ∃ q ∈ S, q ≤ p) ∧ (∀ p, ∃ q ∈ B, q ≤ p) ∧
      let C := DenseIso.image e (pairedFilter high g.dir g.up T ×ˢ H)
      let J := E.productFilter G (E.tailFilter C H')
      let NK := extension N E.cut.R.code J
      let f := Ordinal.principalSegToType (Order.lt_succ κ.ord)
      ∃ L : GenericLift E.j E.cut.P.code E.cut.R.code G J,
        (∀ x ∈ Levy.ordinalSet κ, Elementary.map L.embedding x = x) ∧
        Levy.ordinalSet κ ∈ Elementary.map L.embedding (Levy.ordinalSet κ) ∧
        subsetCode (w c) r ∈ NK ∧ subsetCode (lastCode f.orderIsoIio (entryCoding c)) T ∈ NK ∧
        GenericOver N E.cut.R.code J ∧ (∀ a, ∃ t ∈ T, a ≤ t.height) ∧ DirectedOn (· ≥ ·) T ∧ GenericOver V E.cut.R.code J ∧
        extension V E.cut.R.code J = extension (extension (extension V E.cut.P.code G) (w c) r)
          (prodCode (prodCode (threadCode c high g.dir g.up) E.tailCut.P.code) E.tailCut.Q.code) F := by
  obtain ⟨high,run⟩ := auxiliary_lift_data E v hk hm hr pow inc hi nV gV Psmall c d rc g
  refine ⟨high,?_⟩
  intro F f
  let pV := E.cut.P.posetIn v (hereditarySets_subset v Psmall)
  let vg := pV.extension_zfc v E.cut.P.code_injective gV
  have sub := ground_subset_extension v (pV.conditions ⊤) (gV.top_mem pV)
  have mV : M ⊆ V := fun {x} hx => hereditarySets_subset v (hi ⟨_,hx⟩ ▸ (inc ⟨_,hx⟩).2)
  have mgV : extension M E.cut.P.code G ⊆ extension V E.cut.P.code G := sub_extension mV
  let R := Approx.posetIn (entryCoding c) vg (mgV rc)
  let U := R.extension_zfc vg (Approx.code_injective _) g
  have ir := ground_subset_extension vg (R.conditions ⊤) (g.top_mem R)
  have carD := paired_range_mem c vg (sub hk) (mgV d) (mgV rc)
  let D : PosetIn (extension V E.cut.P.code G) (pairedCode (K := K κ) c) :=
    ⟨fun p => vg.transitive carD (ZFSet.mem_range.2 ⟨p,rfl⟩),carD,paired_order_mem c vg carD⟩
  let t := thread_poset c high g.dir g.up U (D.of_subset ir) (g.code_mem_extension vg R)
  have ht := threadCode_injective c high g.dir g.up
  have qS := E.tailCut.factors_mem (E.cut.factors_mem (E.image_ground ▸ (E.j ⟨_,E.ground_mem⟩).2)).2
  let cp := E.tailCut.P.posetIn U (ir (sub (nV qS.1)))
  let qp := E.tailCut.Q.posetIn U (ir (sub (nV qS.2)))
  obtain ⟨ft,fq⟩ := f.product_factors U (posetIn_prod U t cp) qp (prodCode_injective ht E.tailCut.P.code_injective) E.tailCut.Q.code_injective
  have eq := ft.product_extension U t cp ht E.tailCut.P.code_injective
  obtain ⟨gt,gc⟩ := ft.product_factors U t cp ht E.tailCut.P.code_injective
  obtain ⟨S,B,e,em,ds,db,L,fix,mv,rN,tN,gK,th,td,vK,eqK⟩ := run gt gc (eq ▸ fq)
  have outer := f.product_extension U (posetIn_prod U t cp) qp (prodCode_injective ht E.tailCut.P.code_injective) E.tailCut.Q.code_injective
  rw [eq] at outer
  exact ⟨S,B,e,em,ds,db,L,fix,mv,rN,tN,gK,th,td,vK,eqK.trans outer.symm⟩

end
end Threading.Material
