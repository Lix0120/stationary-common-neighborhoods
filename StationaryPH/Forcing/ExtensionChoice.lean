import StationaryPH.Forcing.NameBound
import StationaryPH.Forcing.OrdinalCover
import StationaryPH.Forcing.ExtensionModel

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {P : Type u} [Preorder P] [OrderTop P] {M : Set ZFSet.{u}} {w : P → ZFSet.{u}} {G : Set P}

private theorem upairTerm {I : Type u} {v f g : I → ZFSet.{u}} {t : ZFSet.{u}} (ht : t ∈ M)
    (a : Term M v f) (b : Term M v g) : Term M v (fun i => unorderedPairCode t (f i) (g i)) :=
  .upair (.pair a (.param ht)) (.pair b (.param ht))

/-- The name with tags ⟨(ξ,τ),p⟩ for the ground enumeration ξ ↦ ⟨τ,p⟩. -/
private theorem ordinalCover (m : PosetIn M w) (modM : ZFCMinus M) (hw : Function.Injective w) (ht : ⊤ ∈ G)
    (a : internalNames M w) :
    ∃ o g : extension M w G, o.1.IsOrdinal ∧
      (∀ i x y, ZFSet.pair i x ∈ g.1 → ZFSet.pair i y ∈ g.1 → x = y) ∧
      ∀ x ∈ a.1.val G, ∃ i ∈ o.1, ZFSet.pair i x ∈ g.1 := by
  obtain ⟨o,ho,e,he⟩ := modM.wellOrder ⟨_,a.2⟩
  let I := Shrink.{u} o.1.toSet
  let s := (equivShrink o.1.toSet).symm
  let v := groundElement o.1
  let tag (i : I) := (e (s i)).1
  let x (i : I) := ZFSet.pair (v i) (tag i)
  have hv : Function.Injective v := Subtype.val_injective.comp s.injective
  have he' : graph (fun i : o.1.toSet => i.1) (fun i => (e i).1) = ZFSet.range x := by
    apply ZFSet.ext; intro z; simp only [graph,ZFSet.mem_range]
    exact ⟨fun ⟨i,hi⟩ => ⟨s.symm i,by simpa [x,v,groundElement,tag,s] using hi⟩,fun ⟨i,hi⟩ => ⟨s i,hi⟩⟩
  have htag (i) : tag i ∈ a.1.code w := (e (s i)).2
  have existsTag (i) : ∃ j, ZFSet.pair ((a.1.child j).code w) (w (a.1.condition j)) = tag i := by
    have h := htag i
    cases a with | mk b hb =>
      cases b with | mk J c p =>
        exact ZFSet.mem_range.1 h
  choose j hj using existsTag
  let c (i : I) := a.1.child (j i)
  let p (i : I) := a.1.condition (j i)
  have codeTag (i) : tag i = ZFSet.pair ((c i).code w) (w (p i)) := (hj i).symm
  let b := Name.mk I (fun i => Name.orderedPair (check (v i)) (c i)) p
  have hκ : ZFSet.range v ∈ M := by rw [show ZFSet.range v = o.1 from range_groundElement o.1]; exact o.2
  have hcheck := modM.checkGraph_mem w (m.conditions ⊤) v hκ
  have tc : Term M x (fun i => (check (v i)).code w) := by
    have h := Term.app (Term.param (v := x) hcheck) Term.input.first
    simpa only [x,firstCoord_pair,valueAt_graph hv] using h
  have ta : Term M x (fun i => (c i).code w) := by
    simpa only [x,codeTag,secondCoord_pair,firstCoord_pair] using (Term.input (W := M) (v := x)).second.first
  have tp : Term M x (fun i => w (p i)) := by
    simpa only [x,codeTag,secondCoord_pair] using (Term.input (W := M) (v := x)).second.second
  have hpair := upairTerm (m.conditions ⊤) (upairTerm (m.conditions ⊤) tc tc) (upairTerm (m.conditions ⊤) tc ta)
  have hb : b.code w ∈ M := by
    have h := modM.termImage_mem (he' ▸ he : ZFSet.range x ∈ M) (Term.pair hpair tp)
    simpa only [b,Name.code,Name.orderedPair_code,orderedPairCode] using h
  have eval (z : ZFSet) : z ∈ b.val G ↔ ∃ i, p i ∈ G ∧ ZFSet.pair (v i) ((c i).val G) = z := by
    rw [b.mem_val_iff_tag]
    change (∃ i, p i ∈ G ∧ (Name.orderedPair (check (v i)) (c i)).val G = z) ↔ _
    simp only [Name.val_orderedPair _ _ ht,val_check ht]
  refine ⟨⟨o.1,ground_subset_extension modM (m.conditions ⊤) ht o.2⟩,⟨b.val G,b,hb,rfl⟩,ho,?_,?_⟩
  · intro ξ x y hx hy
    obtain ⟨i,_,hi⟩ := (eval _).1 hx
    obtain ⟨k,_,hk⟩ := (eval _).1 hy
    obtain rfl := hv ((ZFSet.pair_inj.1 hi).1.trans (ZFSet.pair_inj.1 hk).1.symm)
    exact (ZFSet.pair_inj.1 hi).2.symm.trans (ZFSet.pair_inj.1 hk).2
  · intro y hy
    obtain ⟨k,hk,rfl⟩ := (a.1.mem_val_iff_tag G y).1 hy
    let z := ZFSet.pair ((a.1.child k).code w) (w (a.1.condition k))
    let i := s.symm (e.symm ⟨z,a.1.pair_mem_code w k⟩)
    have hi : tag i = z := by simp [i,tag]
    obtain ⟨hc,hp⟩ := ZFSet.pair_inj.1 ((codeTag i).symm.trans hi)
    refine ⟨v i,(s i).2,(eval _).2 ⟨i,?_,?_⟩⟩
    · exact (hw hp).symm ▸ hk
    · exact congrArg (ZFSet.pair (v i)) (Name.val_eq_of_code_eq w hw G hc)

/-- Set forcing preserves ZFC⁻ with Collection over transitive models. -/
theorem PosetIn.extension_zfc (m : PosetIn M w) (modM : ZFCMinus M) (hw : Function.Injective w)
    (gen : GenericOver M w G) : ZFCMinus (extension M w G) := by
  have zf := m.extension_zf modM hw gen
  refine ⟨zf,?_⟩
  intro A
  obtain ⟨o,g,ho,hfun,hcov⟩ := ordinalCover m modM hw (GenericOver.top_mem gen m) (nameOfValue A)
  exact zf.wellOrder_of_cover A o g ho hfun (val_nameOfValue A ▸ hcov)

end
end Forcing.SetFormula
