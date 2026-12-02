import StationaryPH.Iteration.Recovery

namespace Forcing.Name
open Set SetFormula
universe u
noncomputable section
variable {S : Type u} [Preorder S] [OrderTop S]

/-- The union of the sets attached to the conditions of the generic filter. -/
def unionBelow (f : S → ZFSet.{u}) : Name S :=
  .mk ((s : S) × Shrink.{u} (f s).toSet) (fun i => check (groundElement (f i.1) i.2)) Sigma.fst

theorem check_mem_unionBelow (f : S → ZFSet.{u}) (hm : ∀ ⦃s t⦄, s ≤ t → f t ⊆ f s)
    (z : ZFSet.{u}) (s : S) : (check z).ForcesMem (unionBelow f) s ↔ ∀ t ≤ s, ∃ u ≤ t, z ∈ f u := by
  constructor
  · intro h t ht
    obtain ⟨u,hu,i,hi,he⟩ := h t ht
    have eq := (forcesEq_check_iff z (groundElement (f i.1) i.2) u).1 he
    exact ⟨u,hu,eq ▸ hm hi ((equivShrink (f i.1).toSet).symm i.2).2⟩
  · intro h t ht; obtain ⟨u,hu,hz⟩ := h t ht
    refine ⟨u,hu,⟨u,equivShrink _ ⟨z,hz⟩⟩,le_rfl,(forcesEq_check_iff _ _ _).2 ?_⟩
    simp [groundElement]

end
end Forcing.Name

namespace Threading.Material
open Set Cardinal Extraction.InternalSets Forcing Forcing.SetFormula
universe u
noncomputable section
variable {ν κ : Cardinal.{u}} {M N : Set ZFSet.{u}} (E : Levy.Embedding ν κ M N)
variable {A : Type u} [AddCommGroup A] {r : Set (Approx κ.ord.toType A)}
variable (c : A ↪ ZFSet.{u}) (high : ∀ a, ∃ p ∈ r, a ≤ p.height) (dir : DirectedOn (· ≥ ·) r) (up : IsUpperSet r)
private abbrev P := PairedProduct κ A E.tailCut.P.Condition E.tailCut.Q.Condition

def masterPart (c : A ↪ ZFSet.{u}) (p : Paired κ.ord.toType A) :=
  p.condition.code (entryCoding c) ∪ threadRows c p.rows

def masterName [OrderBot κ.ord.toType] : Name (AuxiliaryOrder E high) :=
  Name.unionBelow (fun s => masterPart c (ofThread high dir up s.1.1))

theorem masterPart_mono {p q : Paired κ.ord.toType A} (h : p ≤ q) : masterPart c q ⊆ masterPart c p := by
  obtain ⟨old,rows⟩ := (pairedOrder_iff c p q).1 h
  exact fun z hz => ZFSet.mem_union.2 ((ZFSet.mem_union.1 hz).imp (fun h => old h) (fun h => rows h))

theorem masterName_mem_iff [OrderBot κ.ord.toType] (z : ZFSet.{u}) (s : AuxiliaryOrder E high) :
    (check z).ForcesMem (masterName E c high dir up) s ↔
      ∀ t ≤ s, ∃ u ≤ t, z ∈ (ofThread high dir up u.1.1).condition.code (entryCoding c) ∪ threadRows c u.1.1.rows :=
by
  apply Name.check_mem_unionBelow (S := AuxiliaryOrder E high) (fun s => masterPart c (ofThread high dir up s.1.1))
  intro u t h
  have ht : u.1.1 ≤ t.1.1 := h.1.1
  exact masterPart_mono c ((genericQuotientIso high dir up).monotone ht)

section
variable {W : Set ZFSet.{u}} (n : ZFCMinus W) [OrderBot κ.ord.toType]
variable (car : ZFSet.range (pairedProductCode E c) ∈ W)
variable (T : Name (AuxiliaryOrder E high))
/-- The nice names on the paired product whose incidence relations are in W give elements of T. -/
def ReadsIn : Prop := ∀ {Y : Type u} (a : SubsetName (P (A := A) E) Y) (y : Y → ZFSet.{u}),
  tagRelation (pairedProductCode E c) y a ∈ W → ∀ s, (auxiliaryRead E high dir up a y).ForcesMem T s

include n car in
theorem unionBelow_in_model (reads : ReadsIn E c high dir up (W := W) T)
    (F : P (A := A) E → ZFSet.{u}) (term : Term W (pairedProductCode E c) F)
    (mono : ∀ ⦃p q⦄, p ≤ q → F q ⊆ F p) (s : AuxiliaryOrder E high) :
    (Name.unionBelow (fun u => F (auxiliaryValue E high dir up u))).ForcesMem T s := by
  let D := (ZFSet.range F).sUnion
  have hD : D ∈ W := n.union_mem (n.termImage_mem car term)
  let v := groundElement D
  let U := Shrink.{u} D.toSet
  let w := pairedProductCode E c
  let z := prodCode v w
  let a : SubsetName (P (A := A) E) U := {i | v i.1 ∈ F i.2}
  have vr : ZFSet.range v ∈ W := (range_groundElement D).symm ▸ hD
  have hz := n.prod_mem vr car
  have rect : ZFSet.range z ∈ W := range_prodCode v w ▸ hz
  let x := Term.input (v := z) (W := W)
  have proj : Term W z (w ∘ Prod.snd) := by simpa only [z,prodCode,secondCoord_pair,Function.comp_apply] using x.second
  have fst : Term W z (v ∘ Prod.fst) := by simpa only [z,prodCode,firstCoord_pair,Function.comp_apply] using x.first
  have inc : tagRelation w v a ∈ W := n.separationReplacement.sep_mem rect fst (term.subst Prod.snd proj)
  let f (u : AuxiliaryOrder E high) := F (auxiliaryValue E high dir up u)
  have eq : (auxiliaryRead E high dir up a v).ForcesEq (Name.unionBelow f) s := by
    constructor
    · rintro ⟨⟨i,u⟩,q,hq,hl⟩ t _ ht
      have mem : v i ∈ f u := mono hl hq
      refine ⟨t,le_rfl,⟨u,equivShrink _ ⟨v i,mem⟩⟩,ht,(Name.forcesEq_check_iff _ _ _).2 ?_⟩
      simp only [groundElement,Equiv.symm_apply_apply]
    · rintro ⟨u,i⟩ t _ ht
      let x := (equivShrink (f u).toSet).symm i
      have h : x.1 ∈ D := ZFSet.mem_sUnion_of_mem x.2 (ZFSet.mem_range.2 ⟨auxiliaryValue E high dir up u,rfl⟩)
      let k := equivShrink D.toSet ⟨x.1,h⟩
      have eq : v k = x.1 := by simp [v,k,groundElement]
      have hit : (k,auxiliaryValue E high dir up u) ∈ a := by change v k ∈ f u; rw [eq]; exact x.2
      refine ⟨t,le_rfl,⟨(k,u),auxiliaryValue E high dir up u,hit,le_rfl⟩,ht,(Name.forcesEq_check_iff _ _ _).2 eq⟩
  exact Name.forcesMem_congr eq (Name.forcesEq_refl _ _) (reads a v inc s)

include n car in
theorem masterName_in_model (reads : ReadsIn E c high dir up (W := W) T) (s : AuxiliaryOrder E high) :
    (masterName E c high dir up).ForcesMem T s := by
  let z := Term.input (W := W) (v := pairedProductCode E c)
  apply unionBelow_in_model E c high dir up n car T reads (fun p => masterPart c p.1.1)
  · simpa only [pairedProductCode,pairedCode,prodCode,firstCoord_pair,secondCoord_pair,masterPart] using
      z.first.first.first.union z.first.first.second
  · exact fun _ _ h => masterPart_mono c h.1.1

end
end
end Threading.Material
