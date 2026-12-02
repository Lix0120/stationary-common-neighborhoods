import StationaryPH.Iteration.IntrinsicCollapse
import StationaryPH.Iteration.Counting
import StationaryPH.Iteration.DenseIsomorphism

namespace Threading.Material
open Set Cardinal FirstOrder Extraction Forcing Forcing.SetFormula Extraction.InternalSets Levy
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {ν κ : Cardinal.{u}} {A : Type u} [AddCommGroup A]

private abbrev codeR (κ : Cardinal.{u}) (c : A ↪ ZFSet.{u}) := Approx.code (K := κ.ord.toType) (entryCoding c)

/-- The models and the parameters for the auxiliary forcing of Lemma 7.4. -/
structure AuxiliaryModel (V : Set ZFSet.{u}) (ν κ : Cardinal.{u}) (B : WeakCompactModel V κ)
    (N : Set ZFSet.{u}) (D : Levy.Poset.{u}) (G : Set D.Condition)
    (c : A ↪ ZFSet.{u}) (r : Set (Approx κ.ord.toType A)) (x : ZFSet.{u}) : Prop where
  successor : κ = Order.succ ν
  power : κ ^< κ = κ
  source_closed : ClosedSequences B.carrier.toSet ℵ₁
  target_closed : ClosedSequences N ℵ₁
  target_set : ∃ t ∈ V, t.toSet = N
  target_ground : N ⊆ V
  hereditary : D.carrier ∈ hereditarySets V κ.ord.toType
  generic_ground : GenericOver V D.code G
  generic_source : GenericOver B.carrier.toSet D.code G
  generic_target : GenericOver N D.code G
  coefficients : ZFSet.range c ∈ extension B.carrier.toSet D.code G
  subtraction : groupSub c ∈ extension B.carrier.toSet D.code G
  approximations : PosetIn (extension B.carrier.toSet D.code G) (codeR κ c)
  generic_approx : GenericOver (extension V D.code G) (codeR κ c) r
  ambient : extension (extension V D.code G) (codeR κ c) r = Set.univ
  parameter : x ∈ extension (extension B.carrier.toSet D.code G) (codeR κ c) r
  model : ZFCMinus (extension (extension B.carrier.toSet D.code G) (codeR κ c) r)
  closed : ClosedOmega (extension (extension B.carrier.toSet D.code G) (codeR κ c) r)
  cardinality : let W := extension (extension B.carrier.toSet D.code G) (codeR κ c) r
                ∃ t : ZFSet.{u}, t.toSet = W ∧ Nonempty (κ.ord.toType ≃ Shrink.{u} t.toSet)
  elementary : let W := extension (extension B.carrier.toSet D.code G) (codeR κ c) r
               ∃ i : W ↪ₑ[setLanguage] {t | HasHereditarySizeLE κ t}, ∀ a, (i a).1 = a.1

namespace AuxiliaryModel
variable {B : WeakCompactModel V κ} {N : Set ZFSet.{u}} {D : Levy.Poset.{u}} {G : Set D.Condition}
variable {c : A ↪ ZFSet.{u}} {r : Set (Approx κ.ord.toType A)} {x : ZFSet.{u}}

theorem small_target (h : AuxiliaryModel V ν κ B N D G c r x) : Small.{u} N := by
  obtain ⟨t,_,eq⟩ := h.target_set
  rw [← eq]
  infer_instance

theorem generic_approx_source (h : AuxiliaryModel V ν κ B N D G c r x) (v : ZFCMinus V) :
    GenericOver (extension B.carrier.toSet D.code G) (codeR κ c) r :=
  h.generic_approx.of_subset (fun _ ⟨a,ha,eq⟩ => ⟨a,v.transitive B.mem_ground ha,eq⟩)

/-- Equation (7.1) in the first extension of the chosen model. -/
theorem dense_isomorphism [Countable A] {E : Levy.Embedding ν κ B.carrier.toSet N}
    {F : Set E.cut.P.Condition} (h : AuxiliaryModel V ν κ B N E.cut.P F c r x)
    (v : ZFCMinus V) (kV : ordinalSet κ ∈ V) (hn : ν.IsRegular) :
    PosetIn (extension B.carrier.toSet E.cut.P.code F) (prodCode (pairedCode (K := κ.ord.toType) c) E.tailCut.P.code) ∧
    ∃ (S : Set (Paired κ.ord.toType A × E.tailCut.P.Condition)) (T : Set E.tailCut.P.Condition) (e : S ≃o T),
      (∀ p, ∃ q ∈ S, q ≤ p) ∧ (∀ p, ∃ q ∈ T, q ≤ p) ∧
      DenseIso.code (prodCode (pairedCode c) E.tailCut.P.code) E.tailCut.P.code e ∈ extension B.carrier.toSet E.cut.P.code F :=
  E.dense_isomorphism v kV hn (h.successor ▸ isRegular_succ hn.1) h.power.le c
    (mk_le_aleph0.trans (E.infinite.trans E.lt.le)) B.inclusion B.inclusion_val h.generic_ground h.hereditary
    h.coefficients h.approximations.carrier

end AuxiliaryModel

private theorem transport_generic {P D : Levy.Poset.{u}} (eq : P = D) (G : Set D.Condition) (h : (D : Levy.Poset.{u}) → Set D.Condition → Prop)
    (H : h D G) : ∃ F : Set P.Condition, (∀ T : Set ZFSet.{u}, extension T P.code F = extension T D.code G) ∧ h P F := by
  subst P; exact ⟨G,fun _ => rfl,H⟩

private theorem hereditary_group (v : ZFCMinus V) (inf : ℵ₀ ≤ κ) (kV : ordinalSet κ ∈ V) (c : A ↪ ZFSet.{u})
    (hc : ∀ a, c a ∈ ordinalSet κ) (coeff : ZFSet.range c ∈ V) (subV : groupSub c ∈ V) :
    ({ZFSet.range c,groupSub c} : ZFSet.{u}) ∈ hereditarySets V κ.ord.toType := by
  have k := hereditary_carrier v inf kV
  apply hereditary_pair v inf kV
  · apply hereditary_of_subset v k coeff
    intro z hz; obtain ⟨a,rfl⟩ := ZFSet.mem_range.1 hz; exact hc a
  · apply hereditary_of_subset v (hereditary_product v inf kV (hereditary_product v inf kV k k) k) subV
    intro z hz; obtain ⟨⟨a,b⟩,rfl⟩ := ZFSet.mem_range.1 hz
    exact ZFSet.pair_mem_prod.2 ⟨ZFSet.pair_mem_prod.2 ⟨hc a,hc b⟩,hc (a-b)⟩

/-- The normal ultrapower of the chosen weak κ-model supplies the embedding and both generics of Lemma 7.4. -/
theorem intrinsic_collapse_ultrapower [Countable A] (v : ZFCMinus V) (pw : HasPowerSet V)
    (R : WeaklyCompactIn V κ) (hn : ν.IsRegular) (hu : ℵ₀ < ν) (hlt : ν < κ)
    (c : A ↪ ZFSet.{u}) (hc : ∀ a, c a ∈ ordinalSet κ) (coeff : ZFSet.range c ∈ V) (subV : groupSub c ∈ V) :
    let D := Levy.collapse v ν (aleph0_pos.trans_le hn.1) (ordinalSet ν) (ordinalSet κ)
    ∀ G : Set D.Condition, GenericOver V D.code G →
      let V₁ := extension V D.code G
      let w := fun p : InternalApprox (κ := κ) V₁ c => codeR κ c p.1
      ∀ r : Set (InternalApprox (κ := κ) V₁ c), GenericOver V₁ w r → extension V₁ w r = Set.univ →
      ∀ x, HasHereditarySizeLE κ x →
      ∃ (B : WeakCompactModel V κ) (N : Set ZFSet.{u}) (E : Levy.Embedding ν κ B.carrier.toSet N) (F : Set E.cut.P.Condition),
        E.cut.P = D ∧ (∀ T : Set ZFSet.{u}, extension T E.cut.P.code F = extension T D.code G) ∧
        AuxiliaryModel V ν κ B N E.cut.P F c (Subtype.val '' r) x := by
  intro D G gen V₁ w r gr amb x hx
  let H := Subtype.val '' r
  obtain ⟨nn₁,rc,gf,eq,full⟩ := intrinsic_collapse_generic v pw hn hlt R.mem c coeff subV G gen r gr amb
  obtain ⟨succ,power,_⟩ := collapse_counting v pw R.strongLimit hn hlt R.mem c
    (mk_le_aleph0.trans (hn.1.trans hlt.le)) G H gen rc gf full
  have reg : κ.IsRegular := succ ▸ isRegular_succ hn.1
  have nV := v.transitive R.mem (mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal ν) ((size_ordinalSet ν).trans_lt hlt))
  have carrier : D.carrier ∈ V := carrier_mem v pw nV nV R.mem
  let p := D.posetIn v carrier
  have ground := ground_subset_extension v (p.conditions ⊤) (gen.top_mem p)
  have nn : NoNewSequences V ν := fun δ hd f a ha hf =>
    p.sequence_mem_of_internallyClosed v D.code_injective gen (internallyClosed v hn _ _) nV δ hd f a ha hf
      (nn₁ δ (hd.trans_le (ord_le_ord.2 hlt.le)) f a (ground ha) hf)
  have seq : HasOrdinalSequences V ν κ := fun δ hd f => nn δ hd (vertex κ ∘ f) _ R.mem (fun i => ZFSet.mem_range.2 ⟨f i,rfl⟩)
  have hp := hereditary_conditions_in v R.strongLimit reg hlt R.mem carrier (fun _ h => (mem_carrier.1 h).2)
  have agree : Embedding.ground (ν := ν) (κ := κ) = D.carrier := ground_eq_internal v seq R.mem hlt
  let group := ({ZFSet.range c,groupSub c} : ZFSet.{u})
  have hgroup := hereditary_group v reg.1 R.mem c hc coeff subV
  let Vg := p.extension_zfc v D.code_injective gen
  have y := hereditary_carrier Vg reg.1 (ground R.mem)
  obtain ⟨B,pM,qM,bgroup,_,bx,bW,co,card,elem⟩ :=
    intrinsic_collapse_model v pw R hn hu hlt c hc coeff subV G gen r gr amb x hx _ y group hgroup
  have hP : Embedding.ground (ν := ν) (κ := κ) ∈ B.carrier.toSet := agree.symm ▸ D.range_code ▸ pM.carrier
  have bV : B.carrier.toSet ⊆ V := fun _ h => v.transitive B.mem_ground h
  have gB := gen.of_subset bV
  have bground := ground_subset_extension B.model (pM.conditions ⊤) (gB.top_mem pM)
  have d := bground (B.model.transitive (show group ∈ B.carrier.toSet from bgroup) (ZFSet.mem_pair.2 (Or.inl rfl)))
  have s := bground (B.model.transitive (show group ∈ B.carrier.toSet from bgroup) (ZFSet.mem_pair.2 (Or.inr rfl)))
  have hn₁ : ℵ₁ ≤ ν := succ_aleph0 ▸ Order.succ_le_of_lt hu
  have hk₁ := hn₁.trans hlt.le
  have cl₁ : ClosedSequencesIn V B.carrier.toSet ℵ₁ := fun δ hd => B.closed δ (hd.trans_le (ord_le_ord.2 hk₁))
  have cl := closedSequences_of_noNew cl₁ (fun δ hd => nn δ (hd.trans_le (ord_le_ord.2 hn₁))) ⟨_,B.mem_ground,fun _ h => h⟩
  have wf := GroundUltrapower.wellFounded B.model B.kappa_mem B.U v B.mem_ground B.ultrafilter_mem (hu.trans hlt) cl₁ B.complete
  let U := normalUltrapower B.model B.kappa_mem B.U wf
  let E := ofUltrapower B.model B.kappa_mem B.U wf hn.1 hlt hP
  have equal : E.cut.P = D := by
    have ext {P Q : Levy.Poset.{u}} (h : P.carrier = Q.carrier) : P = Q := by cases P; cases Q; cases h; rfl
    exact ext (E.lower_eq_ground.trans agree)
  have n := GroundUltrapower.target_mem B.model B.kappa_mem B.U v B.mem_ground B.ultrafilter_mem wf
  have nV := GroundUltrapower.target_subset B.model B.kappa_mem B.U v B.mem_ground B.ultrafilter_mem wf
  have cn := closedSequences_ultrapower B.model E.kappa_mem U E.target.separationReplacement hk₁ cl
  have eqW := eq (extension B.carrier.toSet D.code G)
  rw [eqW] at bx bW co card elem
  obtain ⟨F,fe,pack⟩ := transport_generic equal G (fun P F => AuxiliaryModel V ν κ B (target U) P F c H x)
    ⟨succ,power,cl,cn,n,nV,hp,gen,gB,gen.of_subset nV,d,s,qM,gf,full,bx,bW,co,card,elem⟩
  exact ⟨B,target U,E,F,equal,fe,pack⟩

end
end Threading.Material
