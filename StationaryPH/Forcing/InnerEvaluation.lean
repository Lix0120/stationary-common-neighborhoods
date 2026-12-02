import StationaryPH.Iteration.NamedOmega

namespace Forcing.Name
open Set FirstOrder SetFormula
universe u
noncomputable section
variable {Q : Type u} [Preorder Q] [OrderTop Q]

private def IsChild (a b : Name Q) := ∃ i : b.index, a = b.child i

omit [Preorder Q] [OrderTop Q] in
private theorem descendant_wf : WellFounded (Relation.TransGen (IsChild (Q := Q))) := by
  apply WellFounded.transGen
  constructor
  intro z
  induction z with
  | mk I f c ih =>
    apply Acc.intro; rintro x ⟨i,rfl⟩; exact ih i

private structure Entry (x H : Name Q) where
  i : x.index
  j : (x.child i).index
  k : ((x.child i).child j).index
  condition : Q
  active : condition ≤ x.condition i
  label : ∃ t : Name Q, t.ForcesMem H condition ∧
    (x.child i).ForcesEq ((((x.child i).child j).child k).orderedPair t) condition

private abbrev Entry.first {x H : Name Q} (z : Entry x H) := ((x.child z.i).child z.j).child z.k

private theorem Entry.descendant {x H : Name Q} (z : Entry x H) :
    Relation.TransGen IsChild z.first x :=
  (Relation.TransGen.single ⟨z.k,rfl⟩).tail ⟨z.j,rfl⟩ |>.tail ⟨z.i,rfl⟩

/-- Evaluation of a material name when the name and its interpreting filter are names for Q-forcing. -/
def valuation (H : Name Q) (x : Name Q) : Name Q :=
  descendant_wf.fix (C := fun _ : Name Q => Name Q) (fun z ev => Name.mk (Entry z H) (fun e => ev e.first e.descendant) Entry.condition) x

private theorem valuation_eq (H x : Name Q) : valuation H x =
    .mk (Entry x H) (fun e => valuation H e.first) Entry.condition := by
  rw [valuation,WellFounded.fix_eq]; rfl

private theorem mem_first (a b : Name Q) (s : Q) : (a.unorderedPair a).ForcesMem (a.orderedPair b) s :=
  forcesMem_iff.2 (fun t _ => ⟨t,le_rfl,(⟨false⟩ : ULift.{u} Bool),le_top,forcesEq_refl _ _⟩)

private theorem mem_selfPair (a : Name Q) (s : Q) : a.ForcesMem (a.unorderedPair a) s :=
  forcesMem_iff.2 (fun t _ => ⟨t,le_rfl,(⟨false⟩ : ULift.{u} Bool),le_top,forcesEq_refl _ _⟩)

private theorem findEntry (x H a b : Name Q) {s : Q} (h : (a.orderedPair b).ForcesMem x s)
    (hb : b.ForcesMem H s) (t : Q) (ht : t ≤ s) :
    ∃ r ≤ t, ∃ e : Entry x H, r ≤ e.condition ∧ a.ForcesEq e.first r := by
  obtain ⟨r,hr,i,hi,he⟩ := (forcesMem_iff.1 h) t ht
  have hm := forcesMem_congr (forcesEq_refl _ _) he (mem_first a b r)
  obtain ⟨v,hv,j,_,hj⟩ := (forcesMem_iff.1 hm) r le_rfl
  have hm' := forcesMem_congr (forcesEq_refl _ _) hj (mem_selfPair a v)
  obtain ⟨u,hu,k,_,hk⟩ := (forcesMem_iff.1 hm') v le_rfl
  have hur := hu.trans hv
  have hut := hur.trans hr
  let e : Entry x H := ⟨i,j,k,u,hur.trans hi,b,forcesMem_mono (hut.trans ht) hb,
    forcesEq_trans (forcesEq_symm (forcesEq_mono hur he)) (orderedPair_congr hk (forcesEq_refl _ _))⟩
  exact ⟨u,hut,e,le_rfl,hk⟩

private theorem Entry.related {a b H : Name Q} (e : Entry a H) {s : Q} (h : a.ForcesEq b s) (r : Q) (hr : r ≤ s)
    (he : r ≤ e.condition) : ∃ t ≤ r, ∃ f : Entry b H, t ≤ f.condition ∧ e.first.ForcesEq f.first t := by
  obtain ⟨z,hz,hp⟩ := e.label
  have ha : (a.child e.i).ForcesMem a r := by
    apply forcesMem_iff.2
    exact fun q hq => ⟨q,le_rfl,e.i,(hq.trans he).trans e.active,forcesEq_refl _ _⟩
  have hm := forcesMem_congr (forcesEq_mono he hp) (forcesEq_mono hr h) ha
  exact findEntry b H e.first z hm (forcesMem_mono he hz) r le_rfl

theorem valuation_congr (H : Name Q) {x y : Name Q} {s : Q} (h : x.ForcesEq y s) :
    (valuation H x).ForcesEq (valuation H y) s := by
  revert y s
  apply (descendant_wf (Q := Q)).induction x
  intro x ih y s h
  rw [valuation_eq H x,valuation_eq H y]
  constructor
  · intro e q hq he
    obtain ⟨r,hr,f,hf,ef⟩ := e.related h q hq he
    exact ⟨r,hr,f,hf,ih e.first e.descendant ef⟩
  · intro f q hq hf
    obtain ⟨r,hr,e,he,fe⟩ := f.related (forcesEq_symm h) q hq hf
    exact ⟨r,hr,e,he,ih e.first e.descendant (forcesEq_symm fe)⟩

/-- A member of an evaluated name is locally the evaluation of a name paired with a condition of H. -/
theorem mem_valuation (H x y : Name Q) (s : Q) : y.ForcesMem (valuation H x) s ↔
    ∀ t ≤ s, ∃ r ≤ t, ∃ a b : Name Q, (a.orderedPair b).ForcesMem x r ∧
      b.ForcesMem H r ∧ y.ForcesEq (valuation H a) r := by
  constructor
  · intro h t ht
    rw [valuation_eq] at h
    obtain ⟨r,hr,e,he,eq⟩ := h t ht
    obtain ⟨b,hb,eg⟩ := e.label
    have hm : (x.child e.i).ForcesMem x r := forcesMem_iff.2 (fun u hu =>
      ⟨u,le_rfl,e.i,(hu.trans he).trans e.active,forcesEq_refl _ _⟩)
    exact ⟨r,hr,e.first,b,forcesMem_congr (forcesEq_mono he eg) (forcesEq_refl _ _) hm,forcesMem_mono he hb,eq⟩
  · intro h
    rw [valuation_eq]
    intro t ht
    obtain ⟨r,hr,a,b,hm,hb,eq⟩ := h t ht
    obtain ⟨u,hu,e,he,ef⟩ := findEntry x H a b hm hb r le_rfl
    exact ⟨u,hu.trans hr,e,he,forcesEq_trans (forcesEq_mono hu eq) (valuation_congr H ef)⟩

end
end Forcing.Name
