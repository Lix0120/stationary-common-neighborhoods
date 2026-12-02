import Mathlib.SetTheory.ZFC.Basic
import Mathlib.Order.Directed

/-! Forcing names, their interpretations, and names for subsets of a ground-model set. -/

namespace Forcing

open Set
universe u
variable {P K : Type u}

/-- A P-name is a family of pairs consisting of a name and a condition. -/
inductive Name (P : Type u) : Type (u+1)
  | mk (ι : Type u) (child : ι → Name P) (cond : ι → P) : Name P

noncomputable def Name.val (G : Set P) : Name P → ZFSet.{u}
  | .mk ι child cond => ZFSet.range (fun i : {i : ι // cond i ∈ G} => (child i.val).val G)

noncomputable def check [Top P] (x : ZFSet.{u}) : Name P :=
  ZFSet.mem_wf.fix (fun z rec =>
    Name.mk (Shrink.{u} z.toSet) (fun i =>
      let y := (equivShrink z.toSet).symm i
      rec y.val y.property) (fun _ => ⊤)) x

theorem check_eq [Top P] (x : ZFSet.{u}) : (check x : Name P) =
    Name.mk (Shrink.{u} x.toSet) (fun i => check ((equivShrink x.toSet).symm i).val)
      (fun _ => ⊤) := WellFounded.fix_eq _ _ _

theorem val_check [Top P] {G : Set P} (ht : ⊤ ∈ G) (x : ZFSet.{u}) :
    (check x).val G = x := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
    rw [check_eq, Name.val]
    apply ZFSet.ext
    intro y
    rw [ZFSet.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      let z := (equivShrink x.toSet).symm i.val
      change (check z.val).val G ∈ x
      rw [ih _ z.property]
      exact z.property
    · intro hy
      let z : x.toSet := ⟨y,hy⟩
      refine ⟨⟨equivShrink x.toSet z,ht⟩, ?_⟩
      simpa only [Equiv.symm_apply_apply] using ih y hy

/-- The pairs (check a,p) in a name for a subset of a fixed ground set. -/
abbrev SubsetName (P K : Type u) := Set (K × P)

noncomputable def SubsetName.toName [Top P] (a : SubsetName P K) (v : K → ZFSet.{u}) : Name P :=
  .mk a (fun i => check (v i.val.1)) (fun i => i.val.2)

theorem SubsetName.mem_val [Top P] {G : Set P} (ht : ⊤ ∈ G) (a : SubsetName P K)
    {v : K → ZFSet.{u}} (hv : Function.Injective v) (x : K) :
    v x ∈ (a.toName v).val G ↔ ∃ p ∈ G, (x,p) ∈ a := by
  change v x ∈ ZFSet.range _ ↔ _
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨y,p⟩,hy⟩,hp⟩, h⟩
    change (check (v y)).val G = v x at h
    rw [val_check ht] at h
    exact ⟨p,hp,hv h ▸ hy⟩
  · rintro ⟨p,hp,hx⟩
    exact ⟨⟨⟨(x,p),hx⟩,hp⟩,val_check ht _⟩

section Poset
variable [Preorder P]

/-- A ground element is forced into the name if the tags witnessing membership are dense below p. -/
def SubsetName.Forces (a : SubsetName P K) (p : P) (x : K) : Prop :=
  ∀ q ≤ p, ∃ r ≤ q, ∃ t, r ≤ t ∧ (x,t) ∈ a

theorem SubsetName.forces_mono (a : SubsetName P K) {p q : P} (hq : q ≤ p) {x : K}
    (h : a.Forces p x) : a.Forces q x := fun r hr => h r (hr.trans hq)

theorem SubsetName.forces_of_tag (a : SubsetName P K) {p : P} {x : K} (h : (x,p) ∈ a) :
    a.Forces p x := fun q hq => ⟨q,le_rfl,p,hq,h⟩

theorem SubsetName.forces_of_dense (a : SubsetName P K) {p : P} {x : K}
    (h : ∀ q ≤ p, ∃ r ≤ q, a.Forces r x) : a.Forces p x := by
  intro q hq
  obtain ⟨r,hr,hr'⟩ := h q hq
  obtain ⟨t,ht,s,hs,hx⟩ := hr' r le_rfl
  exact ⟨t,ht.trans hr,s,hs,hx⟩

/-- The dense set deciding membership of x in the interpretation of a. -/
def SubsetName.deciders (a : SubsetName P K) (x : K) : Set P :=
  {q | (∃ t, q ≤ t ∧ (x,t) ∈ a) ∨ ∀ r ≤ q, ∀ t, r ≤ t → (x,t) ∉ a}

theorem SubsetName.deciders_dense (a : SubsetName P K) (x : K) (p : P) :
    ∃ q ≤ p, q ∈ a.deciders x := by
  classical
  by_cases h : ∃ r ≤ p, ∃ t, r ≤ t ∧ (x,t) ∈ a
  · obtain ⟨r,hr,t,ht,hx⟩ := h
    exact ⟨r,hr,Or.inl ⟨t,ht,hx⟩⟩
  · exact ⟨p,le_rfl,Or.inr (fun r hr t ht hx => h ⟨r,hr,t,ht,hx⟩)⟩

/-- The atomic truth lemma for a name for a subset of a ground set. -/
theorem SubsetName.truth [Top P] {G : Set P} (ht : ⊤ ∈ G) (up : IsUpperSet G)
    (dir : DirectedOn (· ≥ ·) G) (a : SubsetName P K) {v : K → ZFSet.{u}}
    (hv : Function.Injective v) (x : K) (generic : (G ∩ a.deciders x).Nonempty) :
    v x ∈ (a.toName v).val G ↔ ∃ p ∈ G, a.Forces p x := by
  rw [a.mem_val ht hv]
  constructor
  · rintro ⟨p,hp,hx⟩
    exact ⟨p,hp,a.forces_of_tag hx⟩
  · rintro ⟨p,hp,hx⟩
    obtain ⟨q,hq,hyes | hno⟩ := generic
    · obtain ⟨t,hqt,hxt⟩ := hyes
      exact ⟨t,up hqt hq,hxt⟩
    · obtain ⟨r,_,hrp,hrq⟩ := dir p hp q hq
      obtain ⟨s,hs,t,hst,hxt⟩ := hx r hrp
      exact (hno s (hs.trans hrq) t hst hxt).elim

end Poset
end Forcing
