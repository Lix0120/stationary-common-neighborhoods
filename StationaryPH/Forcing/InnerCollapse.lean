import StationaryPH.Forcing.InnerForcing

namespace Forcing.Name
universe u
variable {Q : Type u} [Preorder Q] [OrderTop Q]
open private Forcing.Name.descendant_wf from StationaryPH.Forcing.InnerEvaluation

omit [Preorder Q] [OrderTop Q] in
theorem component_induction {F : Name Q → Prop}
    (step : ∀ a, (∀ (i : a.index) (j : (a.child i).index) (k : ((a.child i).child j).index), F (((a.child i).child j).child k)) → F a)
    (a : Name Q) : F a := by
  apply (Forcing.Name.descendant_wf (Q := Q)).induction a
  intro x ih; apply step; intro i j k
  exact ih _ (((Relation.TransGen.single ⟨k,rfl⟩).tail ⟨j,rfl⟩).tail ⟨i,rfl⟩)

theorem first_locally {a b x : Name Q} {q : Q} (h : (a.orderedPair b).ForcesMem x q)
    (t : Q) (ht : t ≤ q) : ∃ u ≤ t, ∃ (i : x.index) (j : (x.child i).index) (k : ((x.child i).child j).index),
      a.ForcesEq (((x.child i).child j).child k) u := by
  obtain ⟨r,hr,i,_,e⟩ := forcesMem_iff.1 h t ht
  have l := forcesMem_congr (forcesEq_refl _ _) e (left_mem_pair (a.unorderedPair a) (a.unorderedPair b) r)
  obtain ⟨s,hs,j,_,ej⟩ := forcesMem_iff.1 l r le_rfl
  have l' := forcesMem_congr (forcesEq_refl _ _) ej (left_mem_pair a a s)
  obtain ⟨u,hu,k,_,ek⟩ := forcesMem_iff.1 l' s le_rfl
  exact ⟨u,hu.trans (hs.trans hr),i,j,k,ek⟩

end Forcing.Name

namespace Forcing.ForcedEmbedding
open Set Cardinal FirstOrder SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {P Q : Type u} [Preorder P] [Preorder Q] [OrderTop Q] {W : Set ZFSet.{u}} {κ : Cardinal.{u}} {w : P → ZFSet.{u}}
variable (j : ForcedEmbedding W κ Q ⊤) (m : PosetIn W w) (H : Name Q)

abbrev Valid (a : j.T) (q : Q) := j.InnerName (j.innerCarrier m) a q
abbrev LEq (a b : j.T) (q : Q) := j.locallyInner m H (isEq (0 : Fin 2) 1) ![a,b] Fin.elim0 q
abbrev LMem (a b : j.T) (q : Q) := j.locallyInner m H (isMem (0 : Fin 2) 1) ![a,b] Fin.elim0 q
abbrev active (a t b : j.T) (q : Q) := (a.1.orderedPair t.1).ForcesMem b.1 q ∧ t.1.ForcesMem H q

theorem Valid.mono {a : j.T} {p q : Q} (h : q ≤ p) (v : j.Valid m a p) : j.Valid m a q :=
  forces_mono _ _ _ _ h v

private theorem local_mono {α : Type} {n : ℕ} {φ : setLanguage.BoundedFormula α n} {a : α → j.T} {b : Fin n → j.T}
    {q t : Q} (h : t ≤ q) (v : j.locallyInner m H φ a b q) : j.locallyInner m H φ a b t := fun s hs => v s (hs.trans h)

theorem locallyInner_of_dense {α : Type} {n : ℕ} {φ : setLanguage.BoundedFormula α n} {a : α → j.T} {b : Fin n → j.T}
    {q : Q} (h : ∀ t ≤ q, ∃ s ≤ t, j.locallyInner m H φ a b s) : j.locallyInner m H φ a b q := by
  intro t ht; obtain ⟨s,hs,H⟩ := h t ht; obtain ⟨r,hr,b,hb⟩ := H s le_rfl; exact ⟨r,hr.trans hs,b,hb⟩

structure AtomicLaws : Prop where
  ext (a b : j.T) (q : Q) (ha : j.Valid m a q) (hb : j.Valid m b q) :
    j.LEq m H a b q ↔ ∀ t ≤ q, ∀ z : j.T, j.Valid m z t → (j.LMem m H z a t ↔ j.LMem m H z b t)
  matching (a b : j.T) (q : Q) (ha : j.Valid m a q) (hb : j.Valid m b q) :
    j.LMem m H a b q ↔ ∀ t ≤ q, ∃ u ≤ t, ∃ z l : j.T, j.active H z l b u ∧ j.LEq m H a z u

namespace AtomicLaws
variable {j m H} (L : AtomicLaws j m H)

include L in
theorem refl (a : j.T) {q : Q} (v : j.Valid m a q) : j.LEq m H a a q :=
  (L.ext _ _ _ v v).2 (fun _ _ _ _ => Iff.rfl)

include L in
theorem symm {a b : j.T} {q : Q} (va : j.Valid m a q) (vb : j.Valid m b q) (e : j.LEq m H a b q) : j.LEq m H b a q :=
  (L.ext _ _ _ vb va).2 (fun r hr z hz => ((L.ext _ _ _ va vb).1 e r hr z hz).symm)

include L in
theorem trans {a b c : j.T} {q : Q} (va : j.Valid m a q) (vb : j.Valid m b q) (vc : j.Valid m c q)
    (e : j.LEq m H a b q) (f : j.LEq m H b c q) : j.LEq m H a c q :=
  (L.ext _ _ _ va vc).2 (fun r hr z hz => ((L.ext _ _ _ va vb).1 e r hr z hz).trans ((L.ext _ _ _ vb vc).1 f r hr z hz))

private theorem active_valid {a b l : j.T} {q : Q} (vb : j.Valid m b q) (act : j.active H a l b q) : j.Valid m a q :=
  j.inner_subname m b a l le_top vb act.1

private theorem active.mono {a b l : j.T} {q t : Q} (ht : t ≤ q) (h : j.active H a l b q) : j.active H a l b t :=
  ⟨Name.forcesMem_mono ht h.1,Name.forcesMem_mono ht h.2⟩

include L in
private theorem mem_active {a b c l : j.T} {q : Q} (va : j.Valid m a q) (vb : j.Valid m b q)
    (h : j.active H c l b q) (e : j.LEq m H a c q) : j.LMem m H a b q :=
  (L.matching _ _ _ va vb).2 (fun t ht => ⟨t,le_rfl,c,l,active.mono ht h,j.local_mono m H ht e⟩)

private theorem val_mem_active {a b l : j.T} {q : Q} (h : j.active H a l b q) :
    (Name.valuation H a.1).ForcesMem (Name.valuation H b.1) q :=
  (Name.mem_valuation H b.1 _ q).2 (fun t ht => ⟨t,le_rfl,a.1,l.1,Name.forcesMem_mono ht h.1,Name.forcesMem_mono ht h.2,Name.forcesEq_refl _ _⟩)

private theorem read_val {a : j.T} {x : Name Q} {q : Q} (h : x.ForcesMem (Name.valuation H a.1) q)
    (t : Q) (ht : t ≤ q) : ∃ r ≤ t, ∃ b l : j.T, j.active H b l a r ∧ x.ForcesEq (Name.valuation H b.1) r := by
  obtain ⟨r,hr,b,l,tag,mem,e⟩ := (Name.mem_valuation H a.1 x q).1 h t ht
  have hp := j.transitive _ _ r le_top (Name.forcesMem_mono le_top a.2) tag
  have hl := j.transitive _ _ r le_top hp (Name.right_mem_pair (b.unorderedPair b) (b.unorderedPair l) r)
  obtain ⟨B,hB⟩ := j.local_member le_top hl (Name.left_mem_pair b l r)
  obtain ⟨L,hL⟩ := j.local_member le_top hl (Name.right_mem_pair b l r)
  exact ⟨r,hr,B,L,⟨Name.forcesMem_congr (Name.forcesEq_symm (Name.orderedPair_congr hB hL)) (Name.forcesEq_refl _ _) tag,
    Name.forcesMem_congr (Name.forcesEq_symm hL) (Name.forcesEq_refl _ _) mem⟩,Name.forcesEq_trans e (Name.forcesEq_symm (Name.valuation_congr H hB))⟩

private abbrev Compare (a b : j.T) (q : Q) := ∀ r ≤ q, ∀ a' b' l k : j.T,
  j.active H a' l a r → j.active H b' k b r →
  ((Name.valuation H a'.1).ForcesEq (Name.valuation H b'.1) r ↔ j.LEq m H a' b' r)

include L in
private theorem flip {a b : j.T} {q : Q} (va : j.Valid m a q) (vb : j.Valid m b q)
    (cmp : Compare (m := m) (H := H) a b q) : Compare (m := m) (H := H) b a q := by
  intro r hr b' a' k l hb ha
  have va' := active_valid (Valid.mono j m hr va) ha
  have vb' := active_valid (Valid.mono j m hr vb) hb
  have h := cmp r hr a' b' l k ha hb
  exact ⟨fun e => L.symm va' vb' (h.1 (Name.forcesEq_symm e)),
    fun e => Name.forcesEq_symm (h.2 (L.symm vb' va' e))⟩

include L in
private theorem sound_subset {a b : j.T} {q : Q} (va : j.Valid m a q) (vb : j.Valid m b q)
    (cmp : Compare (m := m) (H := H) a b q) (e : j.LEq m H a b q) :
    (Name.valuation H a.1).ForcesSubset (Name.valuation H b.1) q := by
  intro z r hr hz
  apply Name.forcesMem_of_dense
  intro t ht
  obtain ⟨u,hu,a',l,ha,ez⟩ := read_val hz t ht
  have huq := hu.trans (ht.trans hr)
  have va' := active_valid (Valid.mono j m huq va) ha
  have hm := L.mem_active va' (Valid.mono j m huq va) ha (L.refl a' va')
  have hm' := ((L.ext a b q va vb).1 e u huq a' va').1 hm
  obtain ⟨v,hv,b',k,hb,ef⟩ := (L.matching a' b u va' (Valid.mono j m huq vb)).1 hm' u le_rfl
  have eq := (cmp v (hv.trans huq) a' b' l k (active.mono hv ha) hb).2 ef
  have hzb := Name.forcesEq_trans (Name.forcesEq_mono hv ez) eq
  exact ⟨v,hv.trans hu,Name.forcesMem_congr (Name.forcesEq_symm hzb) (Name.forcesEq_refl _ _) (val_mem_active hb)⟩

include L in
private theorem complete_subset {a b : j.T} {q : Q} (va : j.Valid m a q) (vb : j.Valid m b q)
    (cmp : Compare (m := m) (H := H) a b q) (e : (Name.valuation H a.1).ForcesSubset (Name.valuation H b.1) q)
    {r : Q} (hr : r ≤ q) (z : j.T) (vz : j.Valid m z r) (hz : j.LMem m H z a r) : j.LMem m H z b r := by
  apply (L.matching z b r vz (Valid.mono j m hr vb)).2
  intro t ht
  obtain ⟨u,hu,a',l,ha,ez⟩ := (L.matching z a r vz (Valid.mono j m hr va)).1 hz t ht
  have huq := hu.trans (ht.trans hr)
  have hm := e _ u huq (val_mem_active ha)
  obtain ⟨v,hv,b',k,hb,ef⟩ := read_val hm u le_rfl
  have hvq := hv.trans huq
  have ha' := active.mono hv ha
  have eq := (cmp v hvq a' b' l k ha' hb).1 ef
  exact ⟨v,hv.trans hu,b',k,hb,L.trans (Valid.mono j m (hv.trans (hu.trans ht)) vz)
    (active_valid (Valid.mono j m hvq va) ha') (active_valid (Valid.mono j m hvq vb) hb) (j.local_mono m H hv ez) eq⟩

include L in
private theorem equality_step {a b : j.T} {q : Q} (va : j.Valid m a q) (vb : j.Valid m b q)
    (cmp : Compare (m := m) (H := H) a b q) :
    (Name.valuation H a.1).ForcesEq (Name.valuation H b.1) q ↔ j.LEq m H a b q := by
  have rev := L.flip va vb cmp
  constructor
  · intro e
    apply (L.ext _ _ _ va vb).2
    intro r hr z vz
    exact ⟨L.complete_subset va vb cmp (Name.forcesSubset_of_eq e) hr z vz,
      L.complete_subset vb va rev (Name.forcesSubset_of_eq (Name.forcesEq_symm e)) hr z vz⟩
  · intro e
    exact Name.eq_of_subset (L.sound_subset va vb cmp e) (L.sound_subset vb va rev (L.symm va vb e))

include L in
theorem equality (a b : j.T) {q : Q} (va : j.Valid m a q) (vb : j.Valid m b q) :
    (Name.valuation H a.1).ForcesEq (Name.valuation H b.1) q ↔ j.LEq m H a b q := by
  let Goal (x : Name Q) := ∀ (a b : j.T) (q : Q), j.Valid m a q → j.Valid m b q → a.1.ForcesEq x q →
    ((Name.valuation H a.1).ForcesEq (Name.valuation H b.1) q ↔ j.LEq m H a b q)
  have all (x : Name Q) : Goal x := by
    induction x using Name.component_induction with | step x ih =>
      intro a b q va vb e
      apply L.equality_step va vb
      intro t ht a' b' l k ha hb
      have va' := active_valid (Valid.mono j m ht va) ha
      have vb' := active_valid (Valid.mono j m ht vb) hb
      have tag := Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_mono ht e) ha.1
      constructor
      · intro eq
        apply j.locallyInner_of_dense
        intro r hr
        obtain ⟨s,hs,i,h,k,el⟩ := Name.first_locally tag r hr
        have hst := hs.trans hr
        exact ⟨s,hs,(ih i h k a' b' s (Valid.mono j m hst va') (Valid.mono j m hst vb') el).1 (Name.forcesEq_mono hst eq)⟩
      · intro eq
        apply Name.forcesEq_of_dense
        intro r hr
        obtain ⟨s,hs,i,h,k,el⟩ := Name.first_locally tag r hr
        have hst := hs.trans hr
        exact ⟨s,hs,(ih i h k a' b' s (Valid.mono j m hst va') (Valid.mono j m hst vb') el).2 (j.local_mono m H hst eq)⟩
  exact all a.1 a b q va vb (Name.forcesEq_refl _ _)

include L in
theorem truth : AtomicInnerTruth j m H := by
  refine ⟨fun a b _ ha hb => L.equality a b ha hb,?_⟩
  intro a b q va vb
  constructor
  · intro h
    apply (L.matching _ _ _ va vb).2
    intro t ht
    obtain ⟨r,hr,z,l,act,e⟩ := read_val h t ht
    have hrq := hr.trans ht
    exact ⟨r,hr,z,l,act,(L.equality a z (Valid.mono j m hrq va) (active_valid (Valid.mono j m hrq vb) act)).1 e⟩
  · intro h
    apply Name.forcesMem_of_dense
    intro t ht
    obtain ⟨r,hr,z,l,act,e⟩ := (L.matching _ _ _ va vb).1 h t ht
    have hrq := hr.trans ht
    have eq := (L.equality a z (Valid.mono j m hrq va) (active_valid (Valid.mono j m hrq vb) act)).2 e
    exact ⟨r,hr,Name.forcesMem_congr (Name.forcesEq_symm eq) (Name.forcesEq_refl _ _) (val_mem_active act)⟩

end AtomicLaws
end
end Forcing.ForcedEmbedding
