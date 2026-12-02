import StationaryPH.Levy.SmallPreservationLift

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {s : ZFSet.{u}} {P I : Type u} [Preorder P] [OrderTop P]
variable {w : P → ZFSet.{u}} {G : Set P}

def modelNameCodes (s : ZFSet.{u}) (w : P → ZFSet.{u}) := s.sep (fun x => ∃ τ : Name P, τ.code w = x)

omit [OrderTop P] in
theorem modelNameCodes_mem (v : ZFCMinus V) (p : PosetIn V w) (hs : s ∈ V) : modelNameCodes s w ∈ V := by
  apply v.sep_mem v.transitive (isName (Sum.inl ()) (Sum.inr ())) (fun _ : Unit => ⟨_,p.carrier⟩) hs
  intro z _
  rw [realize_isName v p _ _ _ rfl]
  exact ⟨fun ⟨σ,he⟩ => ⟨σ.1,he.symm⟩,fun ⟨σ,he⟩ => ⟨⟨σ,show σ.code w ∈ V from he.symm ▸ z.2⟩,he.symm⟩⟩

private def names (s : ZFSet.{u}) (w : P → ZFSet.{u}) (i : Shrink.{u} (modelNameCodes s w).toSet) : internalNames s.toSet w := by
  let z := (equivShrink (modelNameCodes s w).toSet).symm i
  have h := ZFSet.mem_sep.1 z.2
  exact ⟨h.2.choose,show h.2.choose.code w ∈ s from h.2.choose_spec.symm ▸ h.1⟩

omit [Preorder P] [OrderTop P] in
private theorem code_names (i : Shrink.{u} (modelNameCodes s w).toSet) :
    ((names s w i).1).code w = groundElement (modelNameCodes s w) i :=
  (ZFSet.mem_sep.1 ((equivShrink (modelNameCodes s w).toSet).symm i).2).2.choose_spec

omit [Preorder P] [OrderTop P] in
private theorem names_cover (τ : internalNames s.toSet w) : ∃ i, (names s w i).1.code w = τ.1.code w := by
  let x : (modelNameCodes s w).toSet := ⟨_,ZFSet.mem_sep.2 ⟨τ.2,τ.1,rfl⟩⟩
  exact ⟨equivShrink _ x,(code_names _).trans (by simp [x,groundElement])⟩

theorem nameRange_mem (v : ZFCMinus V) (ht : w ⊤ ∈ V) (hg : ⊤ ∈ G)
    (f : I → Name P) (h : ZFSet.range (fun i => (f i).code w) ∈ V) :
    ZFSet.range (fun i => (f i).val G) ∈ extension V w G := by
  let a := Name.mk I f (fun _ => ⊤)
  refine ⟨a,v.termImage_mem h (.pair .input (.param ht)),?_⟩
  apply ZFSet.ext; intro z; rw [a.mem_val_iff_tag,ZFSet.mem_range]
  exact ⟨fun ⟨i,_,he⟩ => ⟨i,he⟩,fun ⟨i,he⟩ => ⟨i,hg,he⟩⟩

theorem orderedValues_mem (v : ZFCMinus V) (ht : w ⊤ ∈ V) (hg : ⊤ ∈ G)
    (a b : I → Name P) (h : graph (fun i => (a i).code w) (fun i => (b i).code w) ∈ V) :
    graph (fun i => (a i).val G) (fun i => (b i).val G) ∈ extension V w G := by
  let t (i : I) := ZFSet.pair ((a i).code w) ((b i).code w)
  let f (i : I) := Name.orderedPair (a i) (b i)
  have L : Term V t (fun i => (a i).code w) := by
    simpa only [t,firstCoord_pair] using (Term.input (W := V) (v := t)).first
  have R : Term V t (fun i => (b i).code w) := by
    simpa only [t,secondCoord_pair] using (Term.input (W := V) (v := t)).second
  have U {x y : I → ZFSet.{u}} (x' : Term V t x) (y' : Term V t y) :
      Term V t (fun i => unorderedPairCode (w ⊤) (x i) (y i)) :=
    .upair (.pair x' (.param ht)) (.pair y' (.param ht))
  have hcode : ZFSet.range (fun i => (f i).code w) ∈ V := by
    simp only [f,Name.orderedPair_code]
    exact v.termImage_mem h (U (U L L) (U L R))
  have H := nameRange_mem v ht hg f hcode
  simpa only [f,Name.val_orderedPair _ _ hg,graph] using H

/-- Evaluation on all material name codes from a ground set is a function in V[G]. -/
theorem materialEvaluation (v : ZFCMinus V) (hs : s ∈ V) (p : PosetIn V w)
    (hw : Function.Injective w) (gen : GenericOver V w G) :
    ∃ r ∈ extension V w G, ∀ τ : internalNames s.toSet w, valueAt r (τ.1.code w) = τ.1.val G := by
  let d := groundElement (modelNameCodes s w)
  let f (i) := (names s w i).1
  have hd : ZFSet.range d ∈ V := (range_groundElement _).symm ▸ modelNameCodes_mem v p hs
  let c (i) := (check (d i) : Name P)
  let C := graph d (fun i => (c i).code w)
  have hC : C ∈ V := v.checkGraph_mem w (p.conditions ⊤) d hd
  have hi : Function.Injective d := Subtype.val_injective.comp (equivShrink _).symm.injective
  have pairs : graph (fun i => (c i).code w) (fun i => (f i).code w) ∈ V := by
    change ZFSet.range _ ∈ V
    have H := v.termImage_mem (v := d) hd (Term.pair (.app (.param hC) .input) .input)
    change ZFSet.range (fun i => ZFSet.pair (valueAt C (d i)) (d i)) ∈ V at H
    simpa only [C,valueAt_graph hi,f,code_names] using H
  have hg := orderedValues_mem v (p.conditions ⊤) (gen.top_mem p) c f pairs
  let r := graph d (fun i => (f i).val G)
  have hr : r ∈ extension V w G := by simpa only [c,val_check (gen.top_mem p)] using hg
  refine ⟨r,hr,?_⟩
  intro τ
  obtain ⟨i,h⟩ := names_cover τ
  have eq : d i = τ.1.code w := (code_names i).symm.trans h
  rw [← eq,show valueAt r (d i) = _ from valueAt_graph hi i]
  exact Name.val_eq_of_code_eq w hw G h

/-- If a transitive ground model is a set of V, its generic extension is a set of V[G]. -/
theorem materialExtension (v : ZFCMinus V) (hs : s ∈ V) (p : PosetIn V w)
    (hw : Function.Injective w) (gen : GenericOver V w G) :
    ∃ S ∈ extension V w G, S.toSet = extension s.toSet w G := by
  let a := names s w
  have hcode : ZFSet.range (fun i => (a i).1.code w) ∈ V := by
    simpa only [a,code_names,range_groundElement] using modelNameCodes_mem v p hs
  refine ⟨_,nameRange_mem v (p.conditions ⊤) (gen.top_mem p) (fun i => (a i).1) hcode,?_⟩
  ext z
  change z ∈ ZFSet.range _ ↔ ∃ τ : Name P, τ.code w ∈ s.toSet ∧ τ.val G = z
  rw [ZFSet.mem_range]
  refine ⟨fun ⟨i,he⟩ => ⟨(a i).1,(a i).2,he⟩,?_⟩
  rintro ⟨τ,hτ,rfl⟩
  obtain ⟨i,he⟩ := names_cover (⟨τ,hτ⟩ : internalNames s.toSet w)
  exact ⟨i,Name.val_eq_of_code_eq w hw G he⟩

/-- The graph of the lift in V[G], when its ground embedding is coded in V. -/
theorem materialLift {N : Set ZFSet.{u}} (v : ZFCMinus V) (m : ZFCMinus s.toSet) (n : Transitive N)
    (hs : s ∈ V) (p : PosetIn V w) (pM : PosetIn s.toSet w)
    (j : s.toSet ↪ₑ[setLanguage] N) (hc : (j ⟨_,pM.carrier⟩).1 = ZFSet.range w)
    (hj : graph (fun x : s.toSet => x.1) (fun x => (j x).1) ∈ V)
    (hw : Function.Injective w) (gen : GenericOver V w G) (J : GenericLift j w w G G) :
    ∃ r ∈ extension V w G, ∀ x : extension s.toSet w G, valueAt r x.1 = (J.embedding x).1 := by
  let a := names s w
  choose b hb using fun i => pM.image_is_name_of_collection j m n hc (a i)
  let f (i) := (a i).1
  let g (i) := (b i).1
  let d (i) := groundElement (modelNameCodes s w) i
  have hd : ZFSet.range d ∈ V := (range_groundElement _).symm ▸ modelNameCodes_mem v p hs
  let e := graph (fun x : s.toSet => x.1) (fun x => (j x).1)
  have he (i) : (g i).code w = valueAt e (d i) := by
    change (g i).code w = valueAt e (groundElement (modelNameCodes s w) i)
    rw [← code_names i]
    exact (hb i).trans (valueAt_graph (f := fun x : s.toSet => (j x).1) Subtype.val_injective ⟨_,(a i).2⟩).symm
  have graphV : graph (fun i => (f i).code w) (fun i => (g i).code w) ∈ V := by
    simpa only [graph,f,a,code_names,he] using v.termImage_mem hd (Term.pair .input (.app (.param hj) .input))
  let x i : extension s.toSet w G := ⟨(f i).val G,f i,(a i).2,rfl⟩
  have eval (i) : (J.embedding (x i)).1 = (g i).val G := J.val (a i) (g i) (hb i)
  let r := graph (fun i => (f i).val G) (fun i => (g i).val G)
  refine ⟨r,orderedValues_mem v (p.conditions ⊤) (gen.top_mem p) f g graphV,?_⟩
  intro z
  have he' : sectionAt r z.1 = {(J.embedding z).1} := by
    apply ZFSet.ext; intro y; rw [mem_sectionAt,ZFSet.mem_singleton,pair_mem_graph]
    constructor
    · rintro ⟨i,hi,hv⟩
      have e : x i = z := Subtype.ext hi
      exact hv.symm.trans ((eval i).symm.trans (congrArg (fun z => (J.embedding z).1) e))
    · rintro rfl
      obtain ⟨τ,hτ,hz⟩ := z.2
      obtain ⟨i,hi⟩ := names_cover (⟨τ,hτ⟩ : internalNames s.toSet w)
      have h : x i = z := Subtype.ext ((Name.val_eq_of_code_eq w hw G hi).trans hz)
      exact ⟨i,congrArg Subtype.val h,(eval i).symm.trans (congrArg (fun z => (J.embedding z).1) h)⟩
  rw [valueAt,he',ZFSet.sUnion_singleton]

end
end Levy
