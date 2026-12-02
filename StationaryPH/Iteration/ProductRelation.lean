import StationaryPH.Iteration.NamedCoordinates

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {P I : Type u} [Preorder P] {M : Set ZFSet.{u}} {w : P → ZFSet.{u}}

theorem PosetIn.forcingTags_mem (m : PosetIn M w) (W : ZFCMinus M) (hw : Function.Injective w)
    (z : I → ZFSet.{u}) (hz : ZFSet.range z ∈ M) (inj : Function.Injective z)
    (a : I → Name P) (q : I → P) (β : internalNames M w)
    (ha : Term M z (fun i => (a i).code w)) (hq : Term M z (w ∘ q)) :
    subsetCode z {i | (a i).ForcesMem β.1 (q i)} ∈ M := by
  have F := W.termImage_mem hz (.pair .input ha)
  have Q := W.termImage_mem hz (.pair .input hq)
  let env : Fin 5 → M := ![⟨graph z (fun i => (a i).code w),F⟩,⟨graph z (w ∘ q),Q⟩,
    ⟨ZFSet.range w,m.carrier⟩,⟨orderCode w,m.order⟩,⟨β.1.code w,β.2⟩]
  let φ : Fml (Unit ⊕ Fin 5) := exSets fun i b => exSets fun j p =>
    hasEdge (j (i (.inr 0))) (j (i (.inl ()))) (j b) ⊓ hasEdge (j (i (.inr 1))) (j (i (.inl ()))) p ⊓
    memF (j (i (.inr 2))) (j (i (.inr 3))) (j b) (j (i (.inr 4))) p
  let T := {i | (a i).ForcesMem β.1 (q i)}
  have defn (x : M) (i : I) (hx : x.1 = z i) : φ.Realize (Sum.elim (fun _ => x) env) ↔ i ∈ T := by
    let ρ := Sum.elim (fun _ : Unit => x) env
    change φ.Realize ρ ↔ _
    rw [show φ = _ from rfl,realize_exSets]; constructor
    · rintro ⟨b,hb⟩
      obtain ⟨p,h⟩ := (realize_exSets ..).1 hb
      rw [Language.Formula.realize_inf,Language.Formula.realize_inf,realize_hasEdge W.transitive,realize_hasEdge W.transitive] at h
      obtain ⟨k,hk,hb⟩ := pair_mem_graph.1 h.1.1
      obtain ⟨l,hl,hp⟩ := pair_mem_graph.1 h.1.2
      have eqk : k = i := inj (hk.trans hx)
      have eql : l = i := inj (hl.trans hx)
      subst k; subst l
      exact (realize_memF hw W m (extend (extend ρ b) p) _ _ _ _ _ rfl rfl (a i) β.1 (q i) hb.symm rfl hp.symm).1 h.2
    · intro h
      have ha' : ZFSet.pair x.1 ((a i).code w) ∈ graph z (fun i => (a i).code w) := pair_mem_graph.2 ⟨i,hx.symm,rfl⟩
      let b : M := ⟨(a i).code w,(coordinates_mem W.transitive F ha').2⟩
      let p : M := ⟨w (q i),m.conditions _⟩
      refine ⟨b,(realize_exSets ..).2 ⟨p,?_⟩⟩
      rw [Language.Formula.realize_inf,Language.Formula.realize_inf,realize_hasEdge W.transitive,realize_hasEdge W.transitive]
      exact ⟨⟨ha',pair_mem_graph.2 ⟨i,hx.symm,rfl⟩⟩,(realize_memF hw W m (extend (extend ρ b) p) _ _ _ _ _ rfl rfl (a i) β.1 (q i) rfl rfl rfl).2 h⟩
  have h := W.toSeparation.sep_mem W.transitive φ env hz (fun a => a ∈ subsetCode z T) (by
    intro x hx
    obtain ⟨i,hi⟩ := ZFSet.mem_range.1 hx
    rw [defn x i hi.symm,← hi]; exact (val_mem_subsetCode inj).symm)
  have he : (ZFSet.range z).sep (fun a => a ∈ subsetCode z T) = subsetCode z T := by
    ext a; rw [ZFSet.mem_sep]; exact and_iff_right_of_imp (fun h => by obtain ⟨i,_,he⟩ := mem_subsetCode.1 h; exact ZFSet.mem_range.2 ⟨i,he⟩)
  exact he ▸ h

end
end Forcing.SetFormula

namespace Forcing.PartialProduct
open Set FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {P Q R Y S : Type u} [Preorder P] [OrderTop P] [Preorder Q] [OrderTop Q] [Preorder R]
variable (A : PartialProduct M P Q R)
private abbrev axis (p : P) := A.π.symm (p,⊤)

omit [OrderTop Q] in
private theorem namePairTerm {I : Type u} {z f g : I → ZFSet.{u}} (a : Term M z f) (b : Term M z g) :
    Term M z (fun i => orderedPairCode (A.w ⊤) (f i) (g i)) := by
  let t := Term.param (v := z) (A.pP.conditions ⊤)
  let u {f g : I → ZFSet.{u}} (a : Term M z f) (b : Term M z g) := (a.pair t).upair (b.pair t)
  exact u (u a a) (u a b)

omit [OrderTop P] [OrderTop Q] in
private theorem child_code_mem {D : ZFSet.{u}} (hD : IsNameFamily D (ZFSet.range A.w))
    (τ : Name P) (hτ : τ.code A.w ∈ D) (j : τ.index) : (τ.child j).code A.w ∈ D := by
  obtain ⟨b,hb,p,_,eq⟩ := hD _ hτ _ (τ.pair_mem_code A.w j)
  exact (ZFSet.pair_inj.1 eq).1.symm ▸ hb

omit [OrderTop P] [OrderTop Q] in
private theorem pair_first_in_family {D : ZFSet.{u}} (hD : IsNameFamily D (ZFSet.range A.w))
    (τ : Name P) (hτ : τ.code A.w ∈ D) {x y : ZFSet.{u}} (xy : ZFSet.pair x y ∈ τ.val A.G) :
    ∃ σ : Name P, σ.code A.w ∈ D ∧ σ.val A.G = x := by
  obtain ⟨i,_,hi⟩ := (τ.mem_val_iff_tag A.G _).1 xy
  have hs : ({x} : ZFSet) ∈ (τ.child i).val A.G := hi ▸ ZFSet.mem_pair.2 (Or.inl rfl)
  obtain ⟨j,_,hj⟩ := ((τ.child i).mem_val_iff_tag A.G _).1 hs
  have hx : x ∈ ((τ.child i).child j).val A.G := hj ▸ ZFSet.mem_singleton.2 rfl
  obtain ⟨k,_,hk⟩ := (((τ.child i).child j).mem_val_iff_tag A.G _).1 hx
  exact ⟨_,A.child_code_mem hD _ (A.child_code_mem hD _ (A.child_code_mem hD _ hτ i) j) k,hk⟩

/-- Translate a nice Q-name in M[G] to the product forcing, for an arbitrary named Q-generic. -/
theorem niceName_in_namedProduct [Small.{u} M] [OrderTop R] [Preorder S] [OrderTop S]
    (axcode : A.r ∘ A.axis = A.w) (H : GenericFilterName (extension M A.w A.G) A.v S)
    (y : Y → ZFSet.{u}) (a : SubsetName Q Y) (ha : Threading.tagRelation A.v y a ∈ extension M A.w A.G) (s : S) :
    (SubsetName.toName {i : Y × S | ∃ q, (i.1,q) ∈ a ∧ H.mem i.2 q} y).ForcesMem (A.namedProduct H).model s := by
  let J := A.namedProduct H
  let β := nameOfValue (⟨_,ha⟩ : extension M A.w A.G)
  have hb : β.1.val A.G = Threading.tagRelation A.v y a := val_nameOfValue _
  obtain ⟨D,hβD,hD⟩ := A.model.nameFamily A.w A.pP.carrier β.1 β.2
  let I := Shrink.{u} D.1.toSet
  let v : I → ZFSet.{u} := groundElement D.1
  have vm (i : I) : v i ∈ D.1 := ((equivShrink D.1.toSet).symm i).2
  have vr : ZFSet.range v = D.1 := range_groundElement _
  have vi : Function.Injective v := fun i j h => (equivShrink D.1.toSet).symm.injective (Subtype.ext h)
  choose σ hσ using fun i : I => exists_code_of_nameFamily A.w hD (vm i)
  let z := prodCode v A.r
  have hz : ZFSet.range z ∈ M := range_prodCode v A.r ▸ A.model.prod_mem (vr.symm ▸ D.2) A.pR.carrier
  let tr (k : I × R) := Name.orderedPair (σ k.1) (check (A.v (A.π k.2).2))
  let pred (k : I × R) := (tr k).ForcesMem β.1 (A.π k.2).1
  let x := Term.input (W := M) (v := z)
  have parts : Term M z (fun k => prodCode A.w A.v (A.π k.2)) := by
    simpa only [z,prodCode,secondCoord_pair,valueAt_graph A.hr,Function.comp_apply] using (Term.param A.iso_mem).app x.second
  have rq : Term M z (fun k => A.v (A.π k.2).2) := by simpa only [prodCode,secondCoord_pair] using parts.second
  have rp : Term M z (fun k => A.w (A.π k.2).1) := by simpa only [prodCode,firstCoord_pair] using parts.first
  have chk := A.model.checkGraph_mem A.w (A.pP.conditions ⊤) A.v A.pQ.carrier
  have rc : Term M z (fun k => (check (A.v (A.π k.2).2)).code A.w) := by
    simpa only [valueAt_graph A.hv] using (Term.param chk).app rq
  have first : Term M z (fun k => (σ k.1).code A.w) := by simpa only [hσ,z,prodCode,firstCoord_pair] using x.first
  have tf : Term M z (fun k => (tr k).code A.w) := by simpa only [tr,Name.orderedPair_code] using A.namePairTerm first rc
  have tags := A.pP.forcingTags_mem A.model A.hw z hz (prodCode_injective vi A.hr) tr _ β tf rp
  let b : Name R := .mk {k : I × R // pred k} (fun k => (σ k.1.1).mapCondition A.axis) (fun k => k.1.2)
  have cb : b.code A.r ∈ M := by simpa only [b,Name.code,Name.code_mapCondition,axcode,hσ] using tags
  have ht := A.generic.top_mem A.pP
  have pos := A.pQ.of_subset (ground_subset_extension A.model (A.pP.conditions ⊤) ht)
  have axis_mem (p : P) (u : S) : J.mem u (A.axis p) ↔ p ∈ A.G ∧ H.mem u ⊤ := by
    change (A.π (A.π.symm (p,⊤))).1 ∈ A.G ∧ H.mem u (A.π (A.π.symm (p,⊤))).2 ↔ _
    rw [A.π.apply_symm_apply]
  have child (i : I) (u : S) := J.eval_check_of_ground A.axis A.G (fun t p h => ((axis_mem p t).1 h).1) (fun p hp t => by
    obtain ⟨u,hu,hm⟩ := H.dense_top pos t; exact ⟨u,hu,(axis_mem p u).2 ⟨hp,hm⟩⟩) (σ i) u
  have ground (i : I) (q : Q) : (Name.orderedPair (σ i) (check (A.v q))).code A.w ∈ M := by
    rw [Name.orderedPair_code]
    have hm := A.model.transitive D.2 (hσ i ▸ vm i : (σ i).code A.w ∈ D.1)
    have hq := A.model.checkCode_mem A.w (A.pP.conditions ⊤) (A.pQ.conditions q)
    have pair {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) : unorderedPairCode (A.w ⊤) x y ∈ M :=
      A.model.pair_mem (A.model.pairCode_mem hx (A.pP.conditions ⊤)) (A.model.pairCode_mem hy (A.pP.conditions ⊤))
    exact pair (pair hm hm) (pair hm hq)
  have truth (i : I) (q : Q) : ZFSet.pair ((σ i).val A.G) (A.v q) ∈ β.1.val A.G ↔
      ∃ p ∈ A.G, (Name.orderedPair (σ i) (check (A.v q))).ForcesMem β.1 p := by
    simpa only [Name.val_orderedPair _ _ ht,val_check ht] using
      A.generic.atomic_mem_iff A.model.separationReplacement.toSetOperations (A.pP.atomicDefinability A.model A.hw) (ground i q) β.2
  have eq : (J.eval b).ForcesEq (SubsetName.toName {i : Y × S | ∃ q, (i.1,q) ∈ a ∧ H.mem i.2 q} y) s := by
    constructor
    · rintro ⟨⟨⟨i,k⟩,hf⟩,u,⟨hp,hq⟩⟩ t _ hu
      have mem := (truth i (A.π k).2).2 ⟨_,hp,hf⟩
      rw [hb,Threading.tagRelation,mem_subsetCode] at mem
      obtain ⟨⟨l,q⟩,h,he⟩ := mem
      obtain ⟨hl,hv⟩ := ZFSet.pair_inj.1 he
      obtain rfl : q = (A.π k).2 := A.hv hv
      refine ⟨t,le_rfl,⟨(l,u),_,h,hq⟩,hu,?_⟩
      change (J.eval ((σ i).mapCondition A.axis)).ForcesEq (check (y l)) t
      rw [hl]; exact child i t
    · rintro ⟨⟨l,u⟩,q,hq,hm⟩ t _ hu
      have hxy : ZFSet.pair (y l) (A.v q) ∈ β.1.val A.G := hb ▸ mem_subsetCode.2 ⟨(l,q),hq,rfl⟩
      obtain ⟨δ,hδ,hev⟩ := A.pair_first_in_family hD _ hβD hxy
      let i : I := equivShrink D.1.toSet ⟨δ.code A.w,hδ⟩
      have hi : v i = δ.code A.w := by simp [v,i,groundElement]
      have he : (σ i).val A.G = y l := (Name.val_eq_of_code_eq A.w A.hw A.G ((hσ i).trans hi)).trans hev
      obtain ⟨p,hp,hf⟩ := (truth i q).1 (he ▸ hxy)
      let k := A.π.symm (p,q)
      have hk : A.π k = (p,q) := A.π.apply_symm_apply _
      have predk : pred (i,k) := by simpa only [pred,tr,hk] using hf
      have jk : J.mem u k := by change (A.π k).1 ∈ A.G ∧ H.mem u (A.π k).2; rw [hk]; exact ⟨hp,hm⟩
      refine ⟨t,le_rfl,⟨⟨(i,k),predk⟩,u,jk⟩,hu,?_⟩
      change (J.eval ((σ i).mapCondition A.axis)).ForcesEq (check (y l)) t
      rw [← he]; exact child i t
  exact Name.forcesMem_congr eq (Name.forcesEq_refl _ _) (J.mem_model A.model A.pR A.hr ⟨b,cb⟩ s)

end
end Forcing.PartialProduct
