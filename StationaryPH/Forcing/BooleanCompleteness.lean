import StationaryPH.Forcing.BooleanIndices
import StationaryPH.Forcing.SeedComplete

namespace Forcing.BooleanLift
open Set Cardinal FirstOrder Extraction Extraction.InternalSets SetFormula
universe u v
noncomputable section
variable {κ : Cardinal.{u}} {M N : Set ZFSet.{u}} {P Q R : Type u}
    [PartialOrder P] [OrderTop P] [PartialOrder Q] [OrderTop Q] [PartialOrder R] [OrderTop R]
    (A : BooleanLift κ M N P Q R)

private def someEntry : Fml (Fin 3) := exIn 0 fun i y =>
  (memEval (0 : Fin 3) 1 2).relabel ![i 1,i 2,y]

private theorem realize_someEntry {W : Set ZFSet.{u}} (hW : Transitive W) (z : Fin 3 → W) :
    someEntry.Realize z ↔ ∃ x ∈ (z 0).1, (z 1).1 ∈ valueAt (z 2).1 x := by
  simp only [someEntry,realize_exIn hW,Language.Formula.realize_relabel,realize_memEval hW]
  exact ⟨fun ⟨x,h,hx⟩ => ⟨x,h,hx⟩,fun ⟨x,h,hx⟩ => ⟨x,h,hx⟩⟩

private theorem checkedEntry {s : R} (hs : (A.π s).1 ∈ A.G) (d : N) (F : A.names)
    (H : Holds A.names someEntry ![A.checkIn d,A.seedCheck,F] s) :
    ∃ t ≤ s, (A.π t).1 ∈ A.G ∧ ∃ x : N, x.1 ∈ d.1 ∧ t ∈ A.evalAssertion F x := by
  let a : Fin 3 → A.names := ![A.checkIn d,A.seedCheck,F]
  obtain ⟨t,ht,hG,_,x,hx,Hx⟩ := A.checked_witness_below (0 : Fin 3) _ a (D := d) rfl hs H _ le_rfl
  refine ⟨t,ht,hG,x,hx,?_⟩
  let v : Fin 3 → Fin 3 ⊕ Unit := ![.inl 1,.inl 2,.inr ()]
  have rel := (holds_relabel (T := A.names) (memEval (0 : Fin 3) 1 2) v (addArg a (A.checkIn x)) t).1 Hx
  have e : addArg a (A.checkIn x) ∘ v = A.evalArgs F x := by funext i; fin_cases i <;> rfl
  rw [e] at rel
  exact rel

private theorem le_of_rows {J : Type v} (v : J → κ.ord.toType) (d : N)
    (hdom : ∀ x ∈ d.1, ∃ i, vertex κ (v i) = x)
    (f : J → A.algebra) (F : A.W) (hF : ∀ i, valueAt F.1 (vertex κ (v i)) = (A.subsetVal (f i)).1)
    (B : RegularOpen Q) (hf : ∀ i, A.seedValue (f i) ≤ B) (a : A.algebra) (b : A.W) (k : Fin 3 ⊕ Unit)
    (he : ∃ p ∈ A.G,
      ((addArg (A.name ∘ ![A.subsetVal a,b,F]) A.seedCheck k).1).ForcesEq (check d.1) (A.axis p))
    (H : ∀ z : A.W, z.1 ∈ (A.subsetVal a).1 → ∃ x ∈ (extend ![A.subsetVal a,b,F] z k).1, z.1 ∈ valueAt F.1 x) :
    A.seedValue a ≤ B := by
  rw [← A.project_seed]
  intro q hq
  change q ∈ B.val
  rw [← show (Heyting.Regular.toRegular B.val).val = B.val from B.prop.eq]
  apply (mem_regularize _ _).2
  intro t₀ ht₀
  obtain ⟨u₀,hu₀,p₀,hp₀,hs₀⟩ := (mem_regularize _ _).1 hq t₀ ht₀
  let s := A.π.symm (p₀,u₀)
  have hG : (A.π s).1 ∈ A.G := by simpa [s] using hp₀
  have hsa : s ∈ A.groundValue a := hs₀
  let z : Fin 3 → A.W := ![A.subsetVal a,b,F]
  let φ : Fml (Fin 3) := allSets fun j y => (isMem y (j 0)).imp (someEntry.relabel ![k,y,j 2])
  have hφ : φ.Realize z := by
    rw [show φ = _ from rfl,realize_allSets]; intro y
    rw [Language.Formula.realize_imp,realize_isMem,Language.Formula.realize_relabel,realize_someEntry A.modelW.transitive]
    exact H y
  obtain ⟨p,hp,Hp⟩ := A.forced φ z hφ
  obtain ⟨t,ht,htp,htG,_⟩ := A.refine_axis hG hp
  let e : Fin 3 → Fin 3 ⊕ Unit := ![k,.inr (),.inl 2]
  let a' := addArg (A.name ∘ z) A.seedCheck
  have Ht := ((holds_allSets _ _ _).1 Hp A.seedCheck) t htp (Name.forcesMem_mono ht hsa)
  have H' := (holds_relabel (T := A.names) someEntry e a' t).1 Ht
  obtain ⟨p',hp',He⟩ := he
  obtain ⟨r,hrt,hrp,hrG,_⟩ := A.refine_axis htG hp'
  have eqs (i : Fin 3) : ((a' ∘ e) i).1.ForcesEq ((![A.checkIn d,A.seedCheck,A.name F] : Fin 3 → A.names) i).1 r := by
    fin_cases i
    · exact Name.forcesEq_mono hrp He
    · exact Name.forcesEq_refl _ _
    · exact Name.forcesEq_refl _ _
  have Hr := (forces_congr someEntry _ _ Fin.elim0 Fin.elim0 r eqs (fun i => i.elim0)).1
    (forces_mono _ someEntry _ _ hrt H')
  obtain ⟨u,hur,hu,x,hx,hxu⟩ := A.checkedEntry hrG d (A.name F) Hr
  obtain ⟨i,hi⟩ := hdom x.1 hx
  let xi : M := ⟨_,A.vertexM (v i)⟩
  obtain ⟨p'',hp'',He''⟩ := A.agree_row F (f i) xi (A.fixed (v i) _) (hF i)
  obtain ⟨t',ht'u,ht'p,ht'G,_⟩ := A.refine_axis hu hp''
  have ht's : t' ≤ s := ht'u.trans (hur.trans (hrt.trans ht))
  have hq' : (A.π t').2 ≤ t₀ := (show (A.π t').2 ≤ u₀ by simpa [s] using (A.π.monotone ht's).2).trans hu₀
  refine ⟨(A.π t').2,hq',hf i ?_⟩
  rw [← A.project_seed]
  apply A.section_le ht'G
  apply (He'' t' ht'p).2
  have ex : x = ⟨vertex κ (v i),A.vertexN (v i)⟩ := Subtype.ext hi.symm
  have hy := (A.evalAssertion (A.name F) x).lower ht'u hxu
  rw [ex] at hy
  exact hy

theorem union_value_le {J : Type v} [Small.{u} J] (b : κ.ord.toType) (v : J → κ.ord.toType)
    (w : J → ZFSet.{u}) (hw : Function.Injective w) (he : ∀ i, vertex κ (v i) = w i)
    (hb : ∀ i, v i < b) (hv : ∀ y < b, ∃ i, v i = y) (f : J → A.algebra)
    (hg : graph w (fun i => subsetCode (vertex κ) (f i).1) ∈ A.W) (B : RegularOpen Q)
    (hf : ∀ i, A.seedValue (f i) ≤ B) :
    ∃ a : A.algebra, A.seedValue a ≤ B ∧ a.1 = ⋃ i, (f i).1 := by
  let F : A.W := ⟨_,hg⟩
  let d : M := ⟨_,A.vertexM b⟩
  let a : A.algebra := ⟨_,A.modelW.separationReplacement.toSetOperations.iUnion_mem hg⟩
  refine ⟨a,?_,rfl⟩
  refine A.le_of_rows v ⟨vertex κ b,A.vertexN b⟩ ?_ f F (fun i => by rw [he]; exact valueAt_graph hw i)
    B hf a (A.groundW d) (.inl 1) ?_ ?_
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_ordinalValue_iff.1 hx
    obtain ⟨i,rfl⟩ := hv y hy
    exact ⟨i,rfl⟩
  · obtain ⟨p,hp,h⟩ := A.name_check d
    rw [show (A.j d).1 = vertex κ b from A.fixed b _] at h
    exact ⟨p,hp,h⟩
  · intro z hz
    obtain ⟨y,hy,hyz⟩ := mem_subsetCode.1 hz
    obtain ⟨i,hi⟩ := mem_iUnion.1 hy
    refine ⟨vertex κ (v i),ordinalValue_mem.2 (hb i),?_⟩
    change z.1 ∈ valueAt (graph w _) (vertex κ (v i))
    rw [he,valueAt_graph hw]; exact mem_subsetCode.2 ⟨y,hi,hyz⟩

private theorem union_null {J : Type v} [Small.{u} J] (b : κ.ord.toType) (v : J → κ.ord.toType)
    (w : J → ZFSet.{u}) (hw : Function.Injective w) (he : ∀ i, vertex κ (v i) = w i)
    (hb : ∀ i, v i < b) (hv : ∀ y < b, ∃ i, v i = y) (f : J → A.algebra)
    (hg : graph w (fun i => subsetCode (vertex κ) (f i).1) ∈ A.W) (hf : ∀ i, f i ∈ A.ideal) :
    ∃ a ∈ A.ideal, a.1 = ⋃ i, (f i).1 := by
  obtain ⟨a,h,he'⟩ := A.union_value_le b v w hw he hb hv f hg ⊥
    (fun i => (show A.seedValue (f i) = ⊥ from hf i).le)
  exact ⟨a,show A.seedValue a = ⊥ from bot_unique h,he'⟩

/-- A union indexed by an ordinal below κ, for a sequence in M[G]. -/
theorem union_null_below (b : κ.ord.toType) (f : Iio b → A.algebra)
    (hg : graph (fun i : Iio b => vertex κ i) (fun i => subsetCode (vertex κ) (f i).1) ∈ A.W)
    (hf : ∀ i, f i ∈ A.ideal) : ∃ a ∈ A.ideal, a.1 = ⋃ i, (f i).1 :=
  A.union_null b Subtype.val _ (ordinalValue_injective.comp Subtype.val_injective) (fun _ => rfl)
    Subtype.prop (fun i hi => ⟨⟨i,hi⟩,rfl⟩) f hg hf

theorem completeOnSequences {μ : Cardinal.{u}} (hμ : μ ≤ κ) :
    CompleteOnSequences A.modelW.separationReplacement.toSetOperations ordinalValue_injective A.kappaW A.ideal μ := by
  intro δ hδ f hg hf
  let e := Ordinal.principalSegToType (hδ.trans_le (Cardinal.ord_le_ord.2 hμ))
  exact A.union_null e.top e ordinalValue ordinalValue_injective (ordinalValue_principal e) e.lt_top
    (fun _ => e.mem_range_of_rel_top) f hg hf

theorem countable_union_null (hu : ℵ₀ < κ) (f : ℕ → A.algebra)
    (hg : graph natCode (fun i => subsetCode (vertex κ) (f i).1) ∈ A.W)
    (hf : ∀ i, f i ∈ A.ideal) : ∃ a ∈ A.ideal, a.1 = ⋃ i, (f i).1 := by
  letI : WellFoundedLT (ULift.{u} ℕ) := ⟨InvImage.wf ULift.down Nat.lt_wfRel.wf⟩
  obtain ⟨e⟩ : Nonempty (PrincipalSeg ((· < ·) : ULift.{u} ℕ → _ → Prop) ((· < ·) : κ.ord.toType → _ → Prop)) :=
    Ordinal.type_lt_iff.mp (by rw [Ordinal.type_toType,Cardinal.lt_ord,Ordinal.card_type]; simpa using hu)
  refine A.union_null e.top (fun n => e (ULift.up n)) natCode Coding.natCode_injective
    (fun n => (ordinalValue_principal e _).trans (ordinalValue_nat n)) (fun n => e.lt_top _) ?_ f hg hf
  intro y hy
  obtain ⟨⟨n⟩,rfl⟩ := e.mem_range_of_rel_top hy
  exact ⟨n,rfl⟩

/-- The diagonal union of a κ-sequence in M[G] of null sets is null. -/
theorem diagonal_null (f : κ.ord.toType → A.algebra)
    (hg : graph (vertex κ) (fun i => subsetCode (vertex κ) (f i).1) ∈ A.W)
    (hf : ∀ i, f i ∈ A.ideal) : ∃ a ∈ A.ideal, a.1 = {y | ∃ x < y, y ∈ (f x).1} := by
  let F : A.W := ⟨_,hg⟩
  let D := {y | ∃ x < y, y ∈ (f x).1}
  have hc : subsetCode (vertex κ) D = diagonalAlong (kappaSet κ) F.1 := by
    apply ZFSet.ext; intro z
    rw [mem_subsetCode,mem_diagonalAlong]
    constructor
    · rintro ⟨y,⟨x,hx,hy⟩,rfl⟩
      exact ⟨mem_subsetCode.2 ⟨y,trivial,rfl⟩,_,ordinalValue_mem.2 hx,by
        change vertex κ y ∈ valueAt (graph _ _) (vertex κ x)
        rw [valueAt_graph ordinalValue_injective]; exact mem_subsetCode.2 ⟨y,hy,rfl⟩⟩
    · rintro ⟨hz,x,hx,hy⟩
      obtain ⟨y,_,rfl⟩ := mem_subsetCode.1 hz
      obtain ⟨i,hi,rfl⟩ := mem_ordinalValue_iff.1 hx
      change vertex κ y ∈ valueAt (graph _ _) (vertex κ i) at hy
      rw [valueAt_graph ordinalValue_injective,val_mem_subsetCode ordinalValue_injective] at hy
      exact ⟨y,⟨i,hi,hy⟩,rfl⟩
  let k : A.W := ⟨_,A.kappaW⟩
  have hd : diagonalAlong (kappaSet κ) F.1 ∈ A.W := by
    let φ : Fml (Unit ⊕ Unit) := exIn (.inl ()) fun j x => memEval (j (.inl ())) (j (.inr ())) x
    apply A.modelW.toSeparation.sep_mem A.modelW.transitive φ (fun _ => F) A.kappaW
    intro z _
    rw [show φ = _ from rfl,realize_exIn A.modelW.transitive]
    simp only [realize_memEval A.modelW.transitive,extend,Sum.elim_inl,Sum.elim_inr,exists_prop]
  let a : A.algebra := ⟨D,show subsetCode (vertex κ) D ∈ A.W from hc.symm ▸ hd⟩
  refine ⟨a,?_,rfl⟩
  apply (show A.seedValue a ≤ ⊥ → a ∈ A.ideal from fun h => bot_unique h)
  refine A.le_of_rows id ⟨kappaSet κ,A.kappaN⟩ ?_ f F (fun i => valueAt_graph ordinalValue_injective i) ⊥ (fun i => (show A.seedValue (f i) = ⊥ from hf i).le) a k (.inr ()) ?_ ?_
  · intro x hx
    obtain ⟨i,_,e⟩ := mem_subsetCode.1 hx
    exact ⟨i,e⟩
  · exact ⟨⊤,A.generic.top_mem A.pP,Name.forcesEq_refl _ _⟩
  · intro z hz
    change z.1 ∈ subsetCode (vertex κ) D at hz
    exact ((mem_diagonalAlong _ _ _).1 (hc ▸ hz)).2

end
end Forcing.BooleanLift
