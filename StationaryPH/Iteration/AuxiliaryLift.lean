import StationaryPH.Iteration.AuxiliaryLiftData

namespace Threading.Material
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {κ ν : Cardinal.{u}} {M N V : Set ZFSet.{u}} (E : Levy.Embedding ν κ M N)
variable {A : Type u} [AddCommGroup A] [Countable A]
private abbrev K (κ : Cardinal.{u}) := κ.ord.toType
private abbrev w (c : A ↪ ZFSet.{u}) := Approx.code (entryCoding (K := K κ) c)

private theorem sub_extension {P : Type u} {s : P → ZFSet.{u}} {G : Set P} (h : M ⊆ V) : extension M s G ⊆ extension V s G :=
  fun _ ⟨t,ht,eq⟩ => ⟨t,h ht,eq⟩

set_option maxHeartbeats 1600000 in
/-- The two lifts in Lemma 7.4 for generics on T(Φ), C and Q′. The isomorphism
e in (7.1), the transformed C-generic and the master condition are obtained in the proof. -/
theorem auxiliary_lift [OrderBot (K κ)] [NoMaxOrder (K κ)] (v : ZFCMinus V) (hk : Levy.ordinalSet κ ∈ V)
    (hm : ν.IsRegular) (hr : κ.IsRegular) (pow : κ ^< κ ≤ κ)
    (inc : M ↪ₑ[setLanguage] hereditarySets V (K κ)) (hi : ∀ x, (inc x).1 = x.1)
    (nV : N ⊆ V) {G : Set E.cut.P.Condition} (gV : GenericOver V E.cut.P.code G)
    (Psmall : E.cut.P.carrier ∈ hereditarySets V (K κ))
    (c : A ↪ ZFSet.{u}) (coeff : ∀ a, c a ∈ Levy.ordinalSet κ)
    (d : ZFSet.range c ∈ extension M E.cut.P.code G) (s : groupSub c ∈ extension M E.cut.P.code G)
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
      ∃ (L : GenericLift E.j E.cut.P.code E.cut.R.code G J) (D : Levy.Poset.{u})
        (_ : D.carrier = (L.embedding ⟨_,rc⟩).1) (m : D.Condition),
        ∀ U : Set (Iic m), GenericOver (extension N E.cut.R.code J) (fun p : Iic m => D.code p.1) U →
          ∃ L' : GenericLift L.embedding (w c) D.code r (Cone.generate m U),
            (∀ x ∈ Levy.ordinalSet κ, Elementary.map L'.embedding x = x) ∧
            Levy.ordinalSet κ ∈ Elementary.map L'.embedding (Levy.ordinalSet κ) := by
  obtain ⟨high,run⟩ := auxiliary_lift_data E v hk hm hr pow inc hi nV gV Psmall c d rc g
  refine ⟨high,?_⟩
  intro T t H h H' h'
  obtain ⟨S,B,e,em,ds,db,L,fix,mv,rN,tN,gK,th,td,_,_⟩ := run t h h'
  have mV : M ⊆ V := fun {x} hx => hereditarySets_subset v (hi ⟨_,hx⟩ ▸ (inc ⟨_,hx⟩).2)
  let gM := gV.of_subset mV
  let MG := E.sourceP.extension_zfc E.source E.cut.P.code_injective gM
  let NK := E.targetR.extension_zfc E.target E.cut.R.code_injective gK
  have ground := ground_subset_extension E.source (E.sourceP.conditions ⊤) (gM.top_mem E.sourceP)
  let f' := Ordinal.principalSegToType (Order.lt_succ κ.ord)
  exact ⟨S,B,e,em,ds,db,L,second_lift MG NK L.embedding (E.infinite.trans_lt E.lt) (ground E.kappa_mem) fix
    (Elementary.map_val _ (ground E.kappa_mem) ▸ mv) c coeff d s rc (g.of_subset (sub_extension mV)) high f' th td rN tN⟩

end
end Threading.Material
