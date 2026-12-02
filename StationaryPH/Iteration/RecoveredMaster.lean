import StationaryPH.Iteration.MasterUnion

namespace Forcing.Name
open Set SetFormula
universe u
variable {S : Type u} [Preorder S] [OrderTop S]

theorem unionBelow_check {f : S → ZFSet.{u}} {x : ZFSet.{u}} (sub : ∀ s, f s ⊆ x)
    (dense : ∀ z ∈ x, ∀ s, ∃ t ≤ s, z ∈ f t) (s : S) : (unionBelow f).ForcesEq (check x) s := by
  rw [check_eq]; constructor
  · rintro ⟨u,i⟩ t _ _
    let y := (equivShrink (f u).toSet).symm i
    refine ⟨t,le_rfl,equivShrink _ ⟨y.1,sub u y.2⟩,le_top,(forcesEq_check_iff _ _ _).2 ?_⟩
    simp [groundElement,y]
  · intro i t _ _
    let y := (equivShrink x.toSet).symm i
    obtain ⟨u,hu,hy⟩ := dense y.1 y.2 t
    exact ⟨u,hu,⟨u,equivShrink _ ⟨y.1,hy⟩⟩,le_rfl,(forcesEq_check_iff _ _ _).2 (by simp [groundElement,y])⟩

end Forcing.Name

namespace Threading.Material
open Set Cardinal Extraction.InternalSets Forcing Forcing.SetFormula
universe u
noncomputable section
variable {ν κ : Cardinal.{u}} {M N : Set ZFSet.{u}} (E : Levy.Embedding ν κ M N) {A : Type u} [AddCommGroup A]
variable {r : Set (Approx κ.ord.toType A)} (c : A ↪ ZFSet.{u}) (high : ∀ a, ∃ p ∈ r, a ≤ p.height)
variable (dir : DirectedOn (· ≥ ·) r) (up : IsUpperSet r)
private abbrev w (c : A ↪ ZFSet.{u}) := Approx.code (K := κ.ord.toType) (entryCoding c)
private abbrev P := PairedProduct κ A E.tailCut.P.Condition E.tailCut.Q.Condition

theorem threadRows_mem_iff {h : κ.ord.toType} (ψ : One (Iic h) A) (z : ZFSet.{u}) :
    z ∈ threadRows c ψ ↔ ∃ (a : Iic h) (x : Iio a.1),
      tag (ordinalValue a.1) (Levy.ordinalSet κ) (ordinalValue x.1) (c (-ψ a x)) = z := by
  rw [threadRows,ZFSet.mem_range]
  exact ⟨fun ⟨⟨a,x⟩,h⟩ => ⟨a,x,h⟩,fun ⟨a,x,h⟩ => ⟨⟨a,x⟩,h⟩⟩

theorem refine_to_approx [NoMaxOrder κ.ord.toType] (p : Approx κ.ord.toType A) (hp : p ∈ r) (s : AuxiliaryOrder E high) :
    ∃ u ≤ s, (ofThread high dir up u.1.1).condition ≤ p := by
  obtain ⟨b,hb,hh⟩ := Thread.unbounded_heights (genericTwo_coherent high dir) s.1.1 p.height
  let q := (ofThread high dir up b).condition
  have rq : q ∈ r := (genericQuotientIso high dir up b).2
  obtain ⟨a,_,ha,hp'⟩ := dir q rq p hp
  have hq : p.height ≤ q.height := hh
  refine ⟨((b,s.1.2),s.2),⟨⟨hb,le_rfl⟩,le_rfl⟩,⟨hq,fun x y hxy => ?_⟩⟩
  exact (ha.rows ⟨x.1,x.2.trans hq⟩ ⟨y.1,y.2.trans hq⟩ hxy).symm.trans (hp'.rows x y hxy)

theorem old_entry_mem_master [OrderBot κ.ord.toType] [NoMaxOrder κ.ord.toType]
    (p : Approx κ.ord.toType A) (hp : p ∈ r) (s : AuxiliaryOrder E high) :
    (check (w c p)).ForcesSubset (masterName E c high dir up) s := by
  apply (forcesSubset_check_left _ _ _).2
  intro z hz
  apply (masterName_mem_iff E c high dir up z s).2
  intro t _; obtain ⟨u,hu,hp'⟩ := refine_to_approx E high dir up p hp t
  exact ⟨u,hu,ZFSet.mem_union.2 (.inl ((Approx.code_subset (entryCoding c)).2 hp' hz))⟩

private def upperCode (p : Approx κ.ord.toType A) := sectionAt (orderCode (w (κ := κ) c)) (w c p)

private theorem mem_upperCode (p : Approx κ.ord.toType A) (z : ZFSet.{u}) :
    z ∈ upperCode c p ↔ ∃ q, p ≤ q ∧ w c q = z := by
  rw [upperCode,mem_sectionAt,orderCode,mem_subsetCode]
  constructor
  · rintro ⟨⟨b,q⟩,hl,he⟩
    obtain ⟨h,hq⟩ := ZFSet.pair_inj.1 he
    obtain rfl : b = p := Approx.code_injective _ h
    exact ⟨q,hl,hq⟩
  · rintro ⟨q,hl,rfl⟩; exact ⟨(p,q),hl,rfl⟩

theorem check_approxFilter_in_model [OrderBot κ.ord.toType] [NoMaxOrder κ.ord.toType]
    {W : Set ZFSet.{u}} (n : ZFCMinus W) (car : ZFSet.range (pairedProductCode E c) ∈ W)
    (rc : ZFSet.range (w (κ := κ) c) ∈ W) (T : Name (AuxiliaryOrder E high))
    (reads : ReadsIn E c high dir up (W := W) T) (s : AuxiliaryOrder E high) :
    (check (subsetCode (w c) r)).ForcesMem T s := by
  let F (b : P (A := A) E) := upperCode c b.1.1.condition
  let f (u : AuxiliaryOrder E high) := F (auxiliaryValue E high dir up u)
  let x := Term.input (W := W) (v := pairedProductCode E c)
  let pos := Approx.posetIn (entryCoding (K := κ.ord.toType) c) n rc
  have tm : Term W (pairedProductCode E c) F := by
    simpa only [F,upperCode,pairedProductCode,prodCode,pairedCode,firstCoord_pair] using (Term.param pos.order).fiber x.first.first.first
  have mono ⦃p q : P (A := A) E⦄ (h : p ≤ q) : F q ⊆ F p := by
    intro z hz; obtain ⟨b,hb,he⟩ := (mem_upperCode c _ z).1 hz
    exact (mem_upperCode c _ z).2 ⟨b,h.1.1.condition.trans hb,he⟩
  have eq : (Name.unionBelow f).ForcesEq (check (subsetCode (w c) r)) s := by
    apply Name.unionBelow_check
    · intro u z hz
      obtain ⟨p,hp,he⟩ := (mem_upperCode c _ z).1 hz
      exact mem_subsetCode.2 ⟨p,up hp (genericQuotientIso high dir up u.1.1).2,he⟩
    · intro z hz t
      obtain ⟨p,hp,rfl⟩ := mem_subsetCode.1 hz
      obtain ⟨u,hu,hl⟩ := refine_to_approx E high dir up p hp t
      exact ⟨u,hu,(mem_upperCode c _ _).2 ⟨p,hl,rfl⟩⟩
  exact Name.forcesMem_congr eq (Name.forcesEq_refl _ _) (unionBelow_in_model E c high dir up n car T reads F tm mono s)

/-- The name for the new rows at the vertex κ. -/
def lastName [OrderBot κ.ord.toType] : Name (AuxiliaryOrder E high) :=
  Name.unionBelow (fun s => threadRows c s.1.1.rows)

theorem lastName_in_model [OrderBot κ.ord.toType] {W : Set ZFSet.{u}} (n : ZFCMinus W)
    (car : ZFSet.range (pairedProductCode E c) ∈ W) (T : Name (AuxiliaryOrder E high))
    (reads : ReadsIn E c high dir up (W := W) T) (s : AuxiliaryOrder E high) :
    (lastName E c high).ForcesMem T s := by
  let z := Term.input (W := W) (v := pairedProductCode E c)
  apply unionBelow_in_model E c high dir up n car T reads (fun p => threadRows c p.1.1.rows)
  · simpa only [pairedProductCode,prodCode,pairedCode,firstCoord_pair,secondCoord_pair] using z.first.first.second
  · exact fun _ _ h => ((pairedOrder_iff c _ _).1 h.1.1).2

theorem oldName_in_model [OrderBot κ.ord.toType] [NoMaxOrder κ.ord.toType] {W : Set ZFSet.{u}} (n : ZFCMinus W)
    (car : ZFSet.range (pairedProductCode E c) ∈ W) (T : Name (AuxiliaryOrder E high))
    (reads : ReadsIn E c high dir up (W := W) T) (s : AuxiliaryOrder E high) :
    (check (subsetCode (w c) r).sUnion).ForcesMem T s := by
  let F (p : P (A := A) E) := w c p.1.1.condition
  let z := Term.input (W := W) (v := pairedProductCode E c)
  have tm : Term W (pairedProductCode E c) F := by
    simpa only [F,pairedProductCode,prodCode,pairedCode,firstCoord_pair] using z.first.first.first
  have mono ⦃p q : P (A := A) E⦄ (h : p ≤ q) : F q ⊆ F p := (Approx.code_subset _).2 h.1.1.condition
  have eq : (Name.unionBelow (fun s => F (auxiliaryValue E high dir up s))).ForcesEq (check (subsetCode (w c) r).sUnion) s := by
    apply Name.unionBelow_check
    · intro u z hz; exact ZFSet.mem_sUnion_of_mem hz (mem_subsetCode.2 ⟨_,(genericQuotientIso high dir up u.1.1).2,rfl⟩)
    · intro z hz t; obtain ⟨f,hf,hz⟩ := ZFSet.mem_sUnion.1 hz
      obtain ⟨p,hp,rfl⟩ := mem_subsetCode.1 hf
      obtain ⟨u,hu,hl⟩ := refine_to_approx E high dir up p hp t
      exact ⟨u,hu,(Approx.code_subset (entryCoding c)).2 hl hz⟩
  exact Name.forcesMem_congr eq (Name.forcesEq_refl _ _) (unionBelow_in_model E c high dir up n car T reads F tm mono s)

end
end Threading.Material
