import StationaryPH.Iteration.NamedOmega

namespace Forcing.Name
open Set
universe u
variable {S : Type u} [Preorder S] {a b c : Name S} {s t : S}

theorem forcesSubset_refl (a : Name S) (s : S) : a.ForcesSubset a s := fun _ _ _ h => h

theorem forcesSubset_mono (h : t ≤ s) (ab : a.ForcesSubset b s) : a.ForcesSubset b t :=
  fun z u hu => ab z u (hu.trans h)

theorem forcesSubset_trans (ab : a.ForcesSubset b s) (bc : b.ForcesSubset c s) : a.ForcesSubset c s :=
  fun z u hu hm => bc z u hu (ab z u hu hm)

theorem forcesSubset_of_eq (h : a.ForcesEq b s) : a.ForcesSubset b s :=
  fun z u hu hm => forcesMem_congr (forcesEq_refl z u) (forcesEq_mono hu h) hm

end Forcing.Name

namespace Forcing
open Set Cardinal Extraction
universe u
noncomputable section
variable {S : Type u} [Preorder S] [OrderTop S]
namespace NameIteration
variable (D m : Name S)

def value : Option D.index → Name S
  | none => m
  | some i => D.child i

def tag : Option D.index → S
  | none => ⊤
  | some i => D.condition i

/-- Conditions of S followed by the cone below m in D, where D is ordered by reverse inclusion. -/
structure Condition (D m : Name S) where
  first : S
  index : Option D.index
  active : first ≤ tag D index
  master : m.ForcesSubset (value D m index) first

abbrev Condition.second (p : Condition D m) := value D m p.index

instance : Preorder (Condition D m) where
  le p q := p.first ≤ q.first ∧ (q.second D m).ForcesSubset (p.second D m) p.first
  le_refl p := ⟨le_rfl,Name.forcesSubset_refl _ _⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1,Name.forcesSubset_trans (Name.forcesSubset_mono h.1 k.2) h.2⟩

instance : OrderTop (Condition D m) where
  top := ⟨⊤,none,le_rfl,Name.forcesSubset_refl _ _⟩
  le_top p := ⟨le_top,p.master⟩

def Condition.restrict (p : Condition D m) (s : S) (hs : s ≤ p.first) : Condition D m :=
  ⟨s,p.index,hs.trans p.active,Name.forcesSubset_mono hs p.master⟩

theorem Condition.restrict_le (p : Condition D m) (s : S) (hs : s ≤ p.first) : p.restrict D m s hs ≤ p :=
  ⟨hs,Name.forcesSubset_refl _ _⟩

/-- The first coordinate is a forcing projection. -/
def firstGeneric (W : Set ZFSet.{u}) (w : S → ZFSet.{u}) : GenericFilterName W w (Condition D m) :=
  .projection w W Condition.first (fun _ _ h => h.1)
    (fun p s hs => ⟨p.restrict D m s hs,p.restrict_le D m s hs,le_rfl⟩)

theorem second_mem (hm : m.ForcesMem D ⊤) (p : Condition D m) : (p.second D m).ForcesMem D p.first := by
  obtain ⟨s,i,hi,_⟩ := p
  cases i with
  | none => exact Name.forcesMem_mono le_top hm
  | some i => apply Name.forcesMem_iff.2; intro t ht; exact ⟨t,le_rfl,i,ht.trans hi,Name.forcesEq_refl _ _⟩

theorem represent {b : Name S} {s : S} (hb : b.ForcesMem D s) (h : m.ForcesSubset b s) :
    ∀ t ≤ s, ∃ p : Condition D m, p.first ≤ t ∧ b.ForcesEq (p.second D m) p.first := by
  intro t ht
  obtain ⟨u,hu,i,hi,he⟩ := Name.forcesMem_iff.1 hb t ht
  exact ⟨⟨u,some i,hi,Name.forcesSubset_trans (Name.forcesSubset_mono (hu.trans ht) h) (Name.forcesSubset_of_eq he)⟩,hu,he⟩

/-- Every descending countable family of names has a lower bound on a stronger first condition. -/
def CountablyClosed : Prop := ∀ (f : ℕ → Name S) (s : S), (∀ n, (f n).ForcesMem D s) →
  (∀ n k : ℕ, n ≤ k → (f n).ForcesSubset (f k) s) →
  ∃ t ≤ s, ∃ b : Name S, b.ForcesMem D t ∧ ∀ n, (f n).ForcesSubset b t

theorem closedBelow (hc : ClosedBelow (ℵ₁ : Cardinal.{u}) (univ : Set S)) (hm : m.ForcesMem D ⊤)
    (closed : CountablyClosed D) : ClosedBelow (ℵ₁ : Cardinal.{u}) (univ : Set (Condition D m)) := by
  apply SetFormula.closedBelow_alephOne_of_omega
  intro f anti
  let g (n : ULift.{u} ℕ) := (f n.down).first
  have hs : #(ULift.{u} ℕ) < (ℵ₁ : Cardinal.{u}) := mk_le_aleph0_iff.2 (inferInstance : Countable (ULift.{u} ℕ)) |>.trans_lt aleph0_lt_aleph_one
  letI : WellFoundedLT (ULift.{u} ℕ) := ⟨InvImage.wf ULift.down Nat.lt_wfRel.wf⟩
  obtain ⟨s,cs⟩ := Descent.lower_of_lt_closed hc hs g (fun _ _ h => (anti h).1)
  let q (n : ℕ) := (f n).second D m
  have c (n : ℕ) : s ≤ (f n).first := cs ⟨n⟩
  obtain ⟨u,hu,b,hb,hq⟩ := closed q s (fun n => Name.forcesMem_mono (c n) (second_mem D m hm _))
    (fun n k h => Name.forcesSubset_mono (c k) (anti h).2)
  have mb := Name.forcesSubset_trans (Name.forcesSubset_mono (hu.trans (c 0)) (f 0).master) (hq 0)
  obtain ⟨p,hp,he⟩ := represent D m hb mb u le_rfl
  exact ⟨p,fun n => ⟨hp.trans (hu.trans (c n)),Name.forcesSubset_trans (Name.forcesSubset_mono hp (hq n)) (Name.forcesSubset_of_eq he)⟩⟩

end NameIteration
end
end Forcing
