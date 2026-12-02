import StationaryPH.Iteration.AuxiliaryProductData
import StationaryPH.Iteration.TargetClosure

namespace Threading.Material
open Set Cardinal FirstOrder Extraction Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {κ ν : Cardinal.{u}} {M N V : Set ZFSet.{u}} (E : Levy.Embedding ν κ M N)
variable {A : Type u} [AddCommGroup A] [Countable A]
private abbrev K (κ : Cardinal.{u}) := κ.ord.toType
private abbrev w (c : A ↪ ZFSet.{u}) := Approx.code (entryCoding (K := K κ) c)

private theorem sub_extension {P : Type u} {s : P → ZFSet.{u}} {G : Set P} (h : M ⊆ V) : extension M s G ⊆ extension V s G :=
  fun _ ⟨t,ht,eq⟩ => ⟨t,h ht,eq⟩

set_option maxHeartbeats 1600000 in
/-- Lemma 7.4 in the ambient U[h], from the ground closure of N in V. Equality U[h] = V[K] gives countable closure of N[K]. -/
theorem auxiliary_relative_forced_lift [OrderBot (K κ)] [NoMaxOrder (K κ)] (v : ZFCMinus V) (hk : Levy.ordinalSet κ ∈ V)
    (hm : ν.IsRegular) (hu : ℵ₁ ≤ ν) (closed : ClosedSequencesIn V N ℵ₁)
    (bound : ∃ b ∈ V, ∀ x ∈ N, x ∈ b) (hr : κ.IsRegular) (pow : κ ^< κ ≤ κ)
    (inc : M ↪ₑ[setLanguage] hereditarySets V (K κ)) (hi : ∀ x, (inc x).1 = x.1)
    (nV : N ⊆ V) {G : Set E.cut.P.Condition} (gV : GenericOver V E.cut.P.code G)
    (Psmall : E.cut.P.carrier ∈ hereditarySets V (K κ))
    (c : A ↪ ZFSet.{u}) (coeff : ∀ a, c a ∈ Levy.ordinalSet κ)
    (d : ZFSet.range c ∈ extension M E.cut.P.code G) (s : groupSub c ∈ extension M E.cut.P.code G)
    (rc : ZFSet.range (w (κ := κ) c) ∈ extension M E.cut.P.code G)
    {r : Set (Approx (K κ) A)} (g : GenericOver (extension V E.cut.P.code G) (w c) r) :
    ∃ high : ∀ a, ∃ p ∈ r, a ≤ p.height,
    ∀ {F : Set ((Thread (genericTwo r high) × E.tailCut.P.Condition) × E.tailCut.Q.Condition)},
      GenericOver (extension (extension V E.cut.P.code G) (w c) r)
        (prodCode (prodCode (threadCode c high g.dir g.up) E.tailCut.P.code) E.tailCut.Q.code) F →
      extension (extension (extension V E.cut.P.code G) (w c) r)
        (prodCode (prodCode (threadCode c high g.dir g.up) E.tailCut.P.code) E.tailCut.Q.code) F = Set.univ →
    ClosedBelow (ℵ₁ : Cardinal.{u}) (Set.univ : Set ((Thread (genericTwo r high) × E.tailCut.P.Condition) × E.tailCut.Q.Condition)) ∧
    let T := Prod.fst '' (Prod.fst '' F)
    let H := Prod.snd '' (Prod.fst '' F)
    let H' := Prod.snd '' F
    ∃ (S : Set (Paired (K κ) A × E.tailCut.P.Condition)) (B : Set E.tailCut.P.Condition) (e : S ≃o B),
      DenseIso.code (prodCode (pairedCode c) E.tailCut.P.code) E.tailCut.P.code e ∈ extension M E.cut.P.code G ∧
      (∀ p, ∃ q ∈ S, q ≤ p) ∧ (∀ p, ∃ q ∈ B, q ≤ p) ∧
      let C := DenseIso.image e (pairedFilter high g.dir g.up T ×ˢ H)
      let J := E.productFilter G (E.tailFilter C H')
      ∃ (L : GenericLift E.j E.cut.P.code E.cut.R.code G J) (D : Levy.Poset.{u})
        (_ : D.carrier = (L.embedding ⟨_,rc⟩).1) (m : D.Condition),
        ClosedBelow (ℵ₁ : Cardinal.{u}) (univ : Set (Iic m)) ∧
        Nonempty (ForcedEmbedding (extension (extension M E.cut.P.code G) (w c) r) κ D.Condition m) := by
  obtain ⟨high,run⟩ := auxiliary_product_data E v hk hm hr pow inc hi nV gV Psmall c d rc g
  refine ⟨high,?_⟩
  intro F f ambient
  obtain ⟨S,B,e,em,ds,db,L,fix,mv,rN,tN,gK,th,td,vK,eqK⟩ := run f
  let T := Prod.fst '' (Prod.fst '' F)
  let C := DenseIso.image e (pairedFilter high g.dir g.up T ×ˢ (Prod.snd '' (Prod.fst '' F)))
  let J := E.productFilter G (E.tailFilter C (Prod.snd '' F))
  have ⟨nc,omega⟩ := E.target_closed_image v nV hm hu closed bound vK (eqK.trans ambient)
  refine ⟨auxiliary_closed E hm hu hr nc (genericTwo_coherent high g.dir),?_⟩
  obtain ⟨b,_,hb⟩ := bound
  letI : Small.{u} N := small_of_injective (f := fun x : N => (⟨x.1,hb _ x.2⟩ : b.toSet)) (fun _ _ eq => Subtype.ext (congrArg (fun z : b.toSet => z.1) eq))
  letI : Small.{u} (extension N E.cut.R.code J) := small_extension _ E.cut.R.code_injective J
  let NK := E.targetR.extension_zfc E.target E.cut.R.code_injective gK
  have mV : M ⊆ V := fun {x} hx => hereditarySets_subset v (hi ⟨_,hx⟩ ▸ (inc ⟨_,hx⟩).2)
  let gM := gV.of_subset mV
  let MG := E.sourceP.extension_zfc E.source E.cut.P.code_injective gM
  have sub := ground_subset_extension E.source (E.sourceP.conditions ⊤) (gM.top_mem E.sourceP)
  let f' := Ordinal.principalSegToType (Order.lt_succ κ.ord)
  exact ⟨S,B,e,em,ds,db,L,forced_second_lift MG NK L.embedding (E.infinite.trans_lt E.lt) hr omega (sub E.kappa_mem) fix
    (Elementary.map_val _ (sub E.kappa_mem) ▸ mv) c coeff d s rc (g.of_subset (sub_extension mV)) high f' th td rN tN⟩

end
end Threading.Material
