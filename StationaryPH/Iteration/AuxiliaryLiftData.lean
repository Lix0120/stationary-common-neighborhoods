import StationaryPH.Iteration.AuxiliaryValues
import StationaryPH.Iteration.LiftData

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
/-- The isomorphism (7.1), the first lift and the filters in N[K] for the three successive coordinates. -/
theorem auxiliary_lift_data [OrderBot (K κ)] [NoMaxOrder (K κ)] (v : ZFCMinus V) (hk : Levy.ordinalSet κ ∈ V)
    (hm : ν.IsRegular) (hr : κ.IsRegular) (pow : κ ^< κ ≤ κ)
    (inc : M ↪ₑ[setLanguage] hereditarySets V (K κ)) (hi : ∀ x, (inc x).1 = x.1)
    (nV : N ⊆ V) {G : Set E.cut.P.Condition} (gV : GenericOver V E.cut.P.code G)
    (Psmall : E.cut.P.carrier ∈ hereditarySets V (K κ))
    (c : A ↪ ZFSet.{u}) 
    (d : ZFSet.range c ∈ extension M E.cut.P.code G)
    (rc : ZFSet.range (w (κ := κ) c) ∈ extension M E.cut.P.code G)
    {r : Set (Approx (K κ) A)} (g : GenericOver (extension V E.cut.P.code G) (w c) r) :
    ∃ high : ∀ a, ∃ p ∈ r, a ≤ p.height,
    ∀ {T : Set (Thread (genericTwo r high))} (_ : GenericOver (extension (extension V E.cut.P.code G) (w c) r) (threadCode c high g.dir g.up) T)
      {H : Set E.tailCut.P.Condition} (_ : GenericOver (extension (extension (extension V E.cut.P.code G) (w c) r) (threadCode c high g.dir g.up) T) E.tailCut.P.code H)
      {H' : Set E.tailCut.Q.Condition} (_ : GenericOver (extension (extension (extension (extension V E.cut.P.code G) (w c) r) (threadCode c high g.dir g.up) T) E.tailCut.P.code H) E.tailCut.Q.code H'),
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
        extension V E.cut.R.code J = extension (extension (extension (extension (extension V E.cut.P.code G) (w c) r) (threadCode c high g.dir g.up) T) E.tailCut.P.code H) E.tailCut.Q.code H'  := by
  have mV : M ⊆ V := fun {x} hx => hereditarySets_subset v (hi ⟨_,hx⟩ ▸ (inc ⟨_,hx⟩).2)
  have mgV : extension M E.cut.P.code G ⊆ extension V E.cut.P.code G := sub_extension mV
  have ngV : extension N E.cut.P.code G ⊆ extension V E.cut.P.code G := sub_extension nV
  let gM := gV.of_subset mV
  let gN := gV.of_subset nV
  let pos := E.cut.P.posetIn v (hereditarySets_subset v Psmall)
  let vg := pos.extension_zfc v E.cut.P.code_injective gV
  let sub := ground_subset_extension v (pos.conditions ⊤) (gV.top_mem pos)
  have hk' := sub hk
  have rc' := mgV rc
  let high := approximation_heights c vg hk' rc' g
  refine ⟨high,?_⟩
  intro T t H h H' h'
  obtain ⟨pr,S,B,e,ds,db,em⟩ := E.dense_isomorphism v hk hm hr pow c (Cardinal.mk_le_aleph0.trans (E.infinite.trans E.lt.le)) inc hi gV Psmall d rc
  have carD := paired_range_mem c vg hk' (mgV d) rc'
  let D : PosetIn (extension V E.cut.P.code G) (pairedCode (K := K κ) c) :=
    ⟨fun p => vg.transitive carD (ZFSet.mem_range.2 ⟨p,rfl⟩),carD,paired_order_mem c vg carD⟩
  have qS := E.tailCut.factors_mem (E.cut.factors_mem (E.image_ground ▸ (E.j ⟨_,E.ground_mem⟩).2)).2
  let cp := E.tailCut.P.posetIn vg (sub (nV qS.1))
  let R := Approx.posetIn (entryCoding c) vg rc'
  let vgR := R.extension_zfc vg (Approx.code_injective _) g
  have ir := ground_subset_extension vg (R.conditions ⊤) (g.top_mem R)
  let tp := thread_poset c high g.dir g.up vgR (D.of_subset ir) (g.code_mem_extension vg R)
  have gt := ground_subset_extension vgR (tp.conditions ⊤) (t.top_mem tp)
  have th := thread_heights c high g.dir g.up vgR (ir hk') tp t
  obtain ⟨pg,qg⟩ := auxiliary_generics c high vg hk' rc' D cp E.tailCut.P.code_injective g t h h' e (mgV em)
  obtain ⟨L,fix,mv,rN,tN,gK⟩ := first_lift_data E v hk inc hi gM gN c (g.of_subset mgV) high t.up th e em ds db pr H
    ⟨⊤,h.top_mem (cp.of_subset (ir.trans gt))⟩ (pg.of_subset ngV) H' (qg.of_subset (sub_extension ngV))
  obtain ⟨vK,eqK⟩ := E.auxiliary_values v nV gV c (mgV d) rc' g high t h h' e ds db (mgV em)
  exact ⟨S,B,e,em,ds,db,L,fix,mv,rN,tN,gK,th,t.dir,vK,eqK⟩

end
end Threading.Material
