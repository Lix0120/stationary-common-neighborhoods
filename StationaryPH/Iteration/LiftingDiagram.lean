import StationaryPH.Iteration.LiftData

namespace Threading.Material
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
open scoped InitialSeg
universe u
noncomputable section
variable {κ ν : Cardinal.{u}} {M N V : Set ZFSet.{u}} (E : Levy.Embedding ν κ M N)
variable {A : Type u} [AddCommGroup A] [Countable A]
private abbrev K (κ : Cardinal.{u}) := κ.ord.toType
private abbrev rcode (c : A ↪ ZFSet.{u}) := Approx.code (entryCoding (K := K κ) c)

/-- Lemma 7.4. The two generic lifts along P and R. The dense isomorphism (7.1)
is in M[G]. The master condition is in j(R) in N[K]. -/
theorem lifting_diagram [OrderBot (K κ)] [NoMaxOrder (K κ)]
    (v : ZFCMinus V) (hk : Levy.ordinalSet κ ∈ V)
    (inc : M ↪ₑ[setLanguage] hereditarySets V (K κ)) (hi : ∀ x, (inc x).1 = x.1)
    {G : Set E.cut.P.Condition} (gM : GenericOver M E.cut.P.code G) (gN : GenericOver N E.cut.P.code G)
    (c : A ↪ ZFSet.{u}) (coeff : ∀ a, c a ∈ Levy.ordinalSet κ)
    (d : ZFSet.range c ∈ extension M E.cut.P.code G) (s : groupSub c ∈ extension M E.cut.P.code G)
    (rc : ZFSet.range (rcode (κ := κ) c) ∈ extension M E.cut.P.code G)
    {r : Set (Approx (K κ) A)} (gen : GenericOver (extension M E.cut.P.code G) (rcode c) r)
    (high : ∀ a, ∃ p ∈ r, a ≤ p.height) {T : Set (Thread (genericTwo r high))}
    (tu : IsUpperSet T) (td : DirectedOn (· ≥ ·) T) (th : ∀ a, ∃ t ∈ T, a ≤ t.height)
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
    ∃ (L : GenericLift E.j E.cut.P.code E.cut.R.code G K') (D : Levy.Poset.{u})
      (_ : D.carrier = (L.embedding ⟨_,rc⟩).1) (m : D.Condition),
      ∀ U : Set (Iic m), GenericOver (extension N E.cut.R.code K') (fun p : Iic m => D.code p.1) U →
        ∃ L' : GenericLift L.embedding (rcode c) D.code r (Cone.generate m U),
          (∀ x ∈ Levy.ordinalSet κ, Elementary.map L'.embedding x = x) ∧
          Levy.ordinalSet κ ∈ Elementary.map L'.embedding (Levy.ordinalSet κ) := by
  obtain ⟨L,fix,mv,rN,tN,gK⟩ := first_lift_data E v hk inc hi gM gN c gen high tu th e eM dense₀ dense₁ prod H hn gProd H' gH'
  have ground := ground_subset_extension E.source (E.sourceP.conditions ⊤) (gM.top_mem E.sourceP)
  let NK := E.targetR.extension_zfc E.target E.cut.R.code_injective gK
  let f := Ordinal.principalSegToType (Order.lt_succ κ.ord)
  exact ⟨L,second_lift (E.sourceP.extension_zfc E.source E.cut.P.code_injective gM) NK L.embedding (E.infinite.trans_lt E.lt)
    (ground E.kappa_mem) fix (Elementary.map_val _ (ground E.kappa_mem) ▸ mv) c coeff d s rc gen high f th td rN tN⟩

end
end Threading.Material
