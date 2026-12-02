import StationaryPH.Forcing.HereditaryReflection
import StationaryPH.Iteration.CoordinateCarrier
import StationaryPH.Iteration.PairedOrder

namespace Forcing.DenseIso
open Set FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {P Q P' Q' : Type u} [PartialOrder P] [PartialOrder Q] [PartialOrder P'] [PartialOrder Q'] {M : Set ZFSet.{u}}

private def onImage (i : P ≃o P') (S : Set P) : S ≃o i '' S where
  toFun s := ⟨i s.1,s.1,s.2,rfl⟩
  invFun t := ⟨i.symm t.1,by obtain ⟨p,hp,eq⟩ := t.2; rw [← eq,i.symm_apply_apply]; exact hp⟩
  left_inv _ := Subtype.ext (i.symm_apply_apply _)
  right_inv _ := Subtype.ext (i.apply_symm_apply _)
  map_rel_iff' := i.le_iff_le

theorem transport {w : P → ZFSet.{u}} {v : Q → ZFSet.{u}} {w' : P' → ZFSet.{u}} {v' : Q' → ZFSet.{u}}
    (i : P ≃o P') (j : Q ≃o Q') (hi : ∀ p, w' (i p) = w p) (hj : ∀ q, v' (j q) = v q)
    {S : Set P} {T : Set Q} (e : S ≃o T) (hS : ∀ p, ∃ q ∈ S, q ≤ p) (hT : ∀ p, ∃ q ∈ T, q ≤ p) (he : code w v e ∈ M) :
    ∃ (S' : Set P') (T' : Set Q') (e' : S' ≃o T'), (∀ p, ∃ q ∈ S', q ≤ p) ∧ (∀ p, ∃ q ∈ T', q ≤ p) ∧ code w' v' e' ∈ M := by
  let a := onImage i S
  let b := onImage j T
  let e' := a.symm.trans (e.trans b)
  have eq : code w' v' e' = code w v e := by
    apply ZFSet.ext; intro z; simp only [code,graph,ZFSet.mem_range]
    have H (s : S) : ZFSet.pair (w' (a s).1) (v' (e' (a s)).1) = ZFSet.pair (w s.1) (v (e s).1) := by
      simp only [e',OrderIso.trans_apply,a.symm_apply_apply]; exact congrArg₂ ZFSet.pair (hi _) (hj _)
    exact ⟨fun ⟨s,hs⟩ => by obtain ⟨p,rfl⟩ := a.surjective s; exact ⟨p,(H p).symm.trans hs⟩,fun ⟨p,hp⟩ => ⟨a p,(H p).trans hp⟩⟩
  refine ⟨_,_,e',fun p => ?_,fun p => ?_,eq.symm ▸ he⟩
  · obtain ⟨q,hq,hl⟩ := hS (i.symm p); exact ⟨i q,⟨q,hq,rfl⟩,(i.monotone hl).trans_eq (i.apply_symm_apply _)⟩
  · obtain ⟨q,hq,hl⟩ := hT (j.symm p); exact ⟨j q,⟨q,hq,rfl⟩,(j.monotone hl).trans_eq (j.apply_symm_apply _)⟩

end
end Forcing.DenseIso

namespace Levy.Embedding
open Set Cardinal FirstOrder Threading Threading.Material Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {μ κ : Cardinal.{u}} {A : Type u} [AddCommGroup A] {M N V : Set ZFSet.{u}} (E : Embedding μ κ M N)

private def coordIso (hr : κ.IsRegular) : Fn μ κ ≃o E.tailCut.P.Condition := by
  have mem := coordinateCarrier_mem E.infinite E.target hr E.lt E.cut.index_mem E.cut.middle_mem E.ground_mem_target
  let g (p : Fn μ κ) := E.tailCut.P.ofMem (coordinateCode p)
    (mem_carrier.2 ⟨E.target.transitive mem (ZFSet.mem_range.2 ⟨p,rfl⟩),coordinateCode_valid p⟩)
  have ord (p q : Fn μ κ) : g p ≤ g q ↔ p ≤ q := by
    change E.tailCut.P.code (g q) ⊆ E.tailCut.P.code (g p) ↔ _
    simp only [g,Poset.code_ofMem,coordinateCode_subset]
  have onto : Function.Surjective g := by
    intro q; obtain ⟨p,he⟩ := coordinate_decode (mem_carrier.1 (E.tailCut.P.code_mem q)).2
    exact ⟨p,E.tailCut.P.code_injective ((E.tailCut.P.code_ofMem _ _).trans he)⟩
  exact { toEquiv := Equiv.ofBijective g ⟨(OrderEmbedding.ofMapLEIff g ord).injective,onto⟩
          map_rel_iff' := ord _ _ }

private def rightProd (e : Fn μ κ ≃o E.tailCut.P.Condition) :
    (Paired κ.ord.toType A × Fn μ κ) ≃o (Paired κ.ord.toType A × E.tailCut.P.Condition) where
  toEquiv := (Equiv.refl _).prodCongr e.toEquiv
  map_rel_iff' := and_congr Iff.rfl e.le_iff_le

/-- Equation (7.1) in M[G], for the actual coordinate of j(P). Only R and
the coefficient set are needed as additional parameters of the weak model. -/
theorem dense_isomorphism (v : ZFCMinus V) (hk : ordinalSet κ ∈ V)
    (hm : μ.IsRegular) (hr : κ.IsRegular) (pow : κ ^< κ ≤ κ) (c : A ↪ ZFSet.{u}) (small : #A ≤ κ)
    (inc : M ↪ₑ[setLanguage] hereditarySets V κ.ord.toType) (hi : ∀ x, (inc x).1 = x.1)
    {G : Set E.cut.P.Condition} (gV : GenericOver V E.cut.P.code G)
    (ground : E.cut.P.carrier ∈ hereditarySets V κ.ord.toType)
    (coeff : ZFSet.range c ∈ extension M E.cut.P.code G)
    (rc : ZFSet.range (Approx.code (entryCoding (K := κ.ord.toType) c)) ∈ extension M E.cut.P.code G) :
    PosetIn (extension M E.cut.P.code G) (prodCode (pairedCode (K := κ.ord.toType) c) E.tailCut.P.code) ∧
    ∃ (S : Set (Paired κ.ord.toType A × E.tailCut.P.Condition)) (T : Set E.tailCut.P.Condition) (e : S ≃o T),
      (∀ p, ∃ q ∈ S, q ≤ p) ∧ (∀ p, ∃ q ∈ T, q ≤ p) ∧ DenseIso.code (prodCode (pairedCode c) E.tailCut.P.code) E.tailCut.P.code e ∈ extension M E.cut.P.code G := by
  let W := extension M E.cut.P.code G
  have inf := E.infinite.trans E.lt.le
  have uncount := E.infinite.trans_lt E.lt
  have mV : M ⊆ V := fun {x} hx => hereditarySets_subset v (hi ⟨_,hx⟩ ▸ (inc ⟨_,hx⟩).2)
  have gm : GenericOver M E.cut.P.code G := ⟨gV.up,gV.dir,fun D hD => gV.meets D (mV hD)⟩
  let WW := E.sourceP.extension_zfc E.source E.cut.P.code_injective gm
  have sub := ground_subset_extension E.source (E.sourceP.conditions ⊤) (gm.top_mem E.sourceP)
  have vv := E.cut.P.posetIn v (hereditarySets_subset v ground)
  have vg := vv.extension_zfc v E.cut.P.code_injective gV
  obtain ⟨incG,hiG⟩ := elementary_hereditary_extension inf v E.source E.cut.P.code_injective vv E.sourceP hk (E.cut.P.range_code.symm ▸ ground) inc hi gV
  have hC := coordinateCarrier_mem E.infinite WW hr E.lt (sub E.nu_mem) (sub E.kappa_mem) (sub E.ground_mem)
  let D := E.tailCut.P
  let e := E.coordIso hr
  have ec (p) : D.code (e p) = coordinateCode p := D.code_ofMem _ _
  have eq : ZFSet.range D.code = ZFSet.range (coordinateCode (ν := μ) (κ := κ)) := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_range,ZFSet.mem_range]
    exact ⟨fun ⟨q,h⟩ => by obtain ⟨p,rfl⟩ := e.surjective q; exact ⟨p,(ec p).symm.trans h⟩,fun ⟨p,h⟩ => ⟨e p,(ec p).trans h⟩⟩
  have dc := D.posetIn WW (D.range_code ▸ eq.symm ▸ hC)
  letI := Cardinal.noMaxOrder inf
  have pairs := paired_range_mem c WW (sub E.kappa_mem) coeff rc
  have dP : PosetIn W (pairedCode (K := κ.ord.toType) c) := ⟨fun p => WW.transitive pairs (ZFSet.mem_range.2 ⟨p,rfl⟩),pairs,paired_order_mem c WW pairs⟩
  have cp : PosetIn W (coordinateCode (ν := μ) (κ := κ)) := by
    refine ⟨fun p => ec p ▸ dc.conditions (e p),hC,?_⟩
    have o : orderCode (coordinateCode (ν := μ) (κ := κ)) = orderCode D.code := by
      apply ZFSet.ext; intro z; rw [orderCode,orderCode,mem_subsetCode,mem_subsetCode]
      constructor
      · rintro ⟨⟨p,q⟩,h,rfl⟩; exact ⟨(e p,e q),e.monotone h,congrArg₂ ZFSet.pair (ec p) (ec q)⟩
      · rintro ⟨⟨p,q⟩,h,rfl⟩; obtain ⟨p,rfl⟩ := e.surjective p; obtain ⟨q,rfl⟩ := e.surjective q
        exact ⟨(p,q),e.le_iff_le.1 h,congrArg₂ ZFSet.pair (ec p).symm (ec q).symm⟩
    exact o.symm ▸ dc.order
  obtain ⟨S,T,i,ds,dt,ic⟩ := Collapse.denseIso_mem_of_elementary c hm hr E.lt.le uncount pow small WW vg incG hiG (sub E.nu_mem)
    (sub E.kappa_mem) (ground_subset_extension v (vv.conditions ⊤) (gV.top_mem vv) hk) pairs hC (posetIn_prod WW dP cp)
  exact ⟨posetIn_prod WW dP dc,DenseIso.transport (E.rightProd (A := A) e) e (fun p => congrArg (ZFSet.pair (pairedCode c p.1)) (ec p.2)) ec i ds dt ic⟩

end
end Levy.Embedding
