import StationaryPH.Forcing.Model

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {W : Set ZFSet.{u}} {α : Type}

def hasEdge (r a b : α) : Fml α := exIn r fun i t => isPair t (i a) (i b)

theorem realize_hasEdge (hW : Transitive W) (ρ : α → W) (r a b : α) :
    (hasEdge r a b).Realize ρ ↔ ZFSet.pair (ρ a).1 (ρ b).1 ∈ (ρ r).1 := by
  simp only [hasEdge,realize_exIn hW,realize_isPair hW,extend,Sum.elim_inr,Sum.elim_inl]
  exact ⟨fun ⟨_,hp,he⟩ => he ▸ hp,fun h => ⟨_,h,rfl⟩⟩

theorem coordinates_mem (hW : Transitive W) {r a b : ZFSet.{u}} (hr : r ∈ W)
    (hp : ZFSet.pair a b ∈ r) : a ∈ W ∧ b ∈ W := by
  have hab := hW (hW hr hp) (ZFSet.mem_pair.2 (Or.inr rfl) :
    ({a,b} : ZFSet) ∈ ZFSet.pair a b)
  exact ⟨hW hab (ZFSet.mem_pair.2 (Or.inl rfl)),hW hab (ZFSet.mem_pair.2 (Or.inr rfl))⟩

/-- The two membership conditions for a partial collapse graph. -/
def PartialCollapse (d r g : ZFSet.{u}) : Prop :=
  ∀ a ∈ d, ∀ y, ZFSet.pair a y ∈ g →
    (∀ z ∈ y, ∃ b ∈ d, ZFSet.pair b a ∈ r ∧ ZFSet.pair b z ∈ g) ∧
    ∀ b ∈ d, ZFSet.pair b a ∈ r → ∃ z ∈ y, ZFSet.pair b z ∈ g

def isPartialCollapse (d r g : α) : Fml α :=
  allIn d fun i a => allSets fun j y => (hasEdge (j (i g)) (j a) y).imp
    ((allIn y fun k z => exIn (k (j (i d))) fun l b =>
      hasEdge (l (k (j (i r)))) b (l (k (j a))) ⊓ hasEdge (l (k (j (i g)))) b (l z)) ⊓
    (allIn (j (i d)) fun k b => (hasEdge (k (j (i r))) b (k (j a))).imp
      (exIn (k y) fun l z => hasEdge (l (k (j (i g)))) (l b) z)))

theorem realize_isPartialCollapse (hW : Transitive W) (ρ : α → W) (d r g : α) :
    (isPartialCollapse d r g).Realize ρ ↔ PartialCollapse (ρ d).1 (ρ r).1 (ρ g).1 := by
  simp only [isPartialCollapse,realize_allIn hW,realize_allSets,Language.Formula.realize_imp,
    Language.Formula.realize_inf,realize_exIn hW,realize_hasEdge hW,extend,
    Sum.elim_inr,Sum.elim_inl,exists_prop]
  exact ⟨fun H a ha y h => H a ha ⟨y,(coordinates_mem hW (ρ g).2 h).2⟩ h,
    fun H a ha y h => H a ha y h⟩

private theorem partialCollapse_union {d r c : ZFSet.{u}}
    (hc : ∀ g ∈ c, PartialCollapse d r g) : PartialCollapse d r (⋃₀ c) := by
  intro a ha y hy
  obtain ⟨g,hg,h⟩ := ZFSet.mem_sUnion.1 hy
  obtain ⟨h₁,h₂⟩ := hc g hg a ha y h
  constructor
  · intro z hz
    obtain ⟨b,hd,hr,hp⟩ := h₁ z hz
    exact ⟨b,hd,hr,ZFSet.mem_sUnion_of_mem hp hg⟩
  · intro b hb hba
    obtain ⟨z,hz,hp⟩ := h₂ b hb hba
    exact ⟨z,hz,ZFSet.mem_sUnion_of_mem hp hg⟩

theorem ZFMinus.insert_mem (M : ZFMinus W) {x a : ZFSet.{u}} (hx : x ∈ W) (ha : a ∈ W) :
    insert x a ∈ W := by
  have h := M.pair_mem hx hx
  have hs : ({x} : ZFSet) ∈ W := by simpa using h
  have H := M.union_mem (M.pair_mem hs ha)
  convert H using 1
  ext z
  simp

theorem ZFMinus.pairCode_mem (M : ZFMinus W) {x y : ZFSet.{u}} (hx : x ∈ W) (hy : y ∈ W) :
    ZFSet.pair x y ∈ W :=
  M.pair_mem (by simpa using M.pair_mem hx hx) (M.pair_mem hx hy)

def hasLabel (g a : α) : Fml α := (allSets (fun i y => (hasEdge (i g) (i a) y).not)).not

theorem realize_hasLabel (hW : Transitive W) (ρ : α → W) (g a : α) :
    (hasLabel g a).Realize ρ ↔ ∃ y, ZFSet.pair (ρ a).1 y ∈ (ρ g).1 := by
  simp only [hasLabel,Language.Formula.realize_not,realize_allSets,realize_hasEdge hW,
    extend,Sum.elim_inl,Sum.elim_inr,not_forall,not_not]
  exact ⟨fun ⟨y,h⟩ => ⟨y.1,h⟩,fun ⟨y,h⟩ => ⟨⟨y,(coordinates_mem hW (ρ g).2 h).2⟩,h⟩⟩

theorem partialCollapse_step (M : ZFMinus W) (d r : W) (a : ZFSet.{u}) (ha : a ∈ d.1)
    (ih : ∀ b ∈ d.1, ZFSet.pair b a ∈ r.1 →
      ∃ g : W, PartialCollapse d.1 r.1 g.1 ∧ ∃ y, ZFSet.pair b y ∈ g.1) :
    ∃ g : W, PartialCollapse d.1 r.1 g.1 ∧ ∃ y, ZFSet.pair a y ∈ g.1 := by
  let A : W := ⟨a,M.transitive d.2 ha⟩
  let pred := d.1.sep (fun b => ZFSet.pair b a ∈ r.1)
  have hp : pred ∈ W := M.toSeparation.sep_mem M.transitive
    (hasEdge (Sum.inr true) (Sum.inl ()) (Sum.inr false)) (Bool.rec A r) d.2 _
    (fun _ _ => realize_hasEdge M.transitive _ _ _ _)
  have pred_iff (z : ZFSet) : z ∈ pred ↔ z ∈ d.1 ∧ ZFSet.pair z a ∈ r.1 := ZFSet.mem_sep
  let R (b g : W) := PartialCollapse d.1 r.1 g.1 ∧ ∃ y, ZFSet.pair b.1 y ∈ g.1
  let φ := isPartialCollapse (Sum.inr (Sum.inr true)) (Sum.inr (Sum.inr false)) (Sum.inr (Sum.inl ())) ⊓
    hasLabel (Sum.inr (Sum.inl ())) (Sum.inl ())
  obtain ⟨c,hc,hgood⟩ := strong_collection M.transitive M.toSeparation M.toCollection φ (Bool.rec r d)
    ⟨pred,hp⟩ R (fun _ _ => by
      simp only [R,φ,Language.Formula.realize_inf,realize_isPartialCollapse M.transitive,
        realize_hasLabel M.transitive,Sum.elim_inl,Sum.elim_inr])
    (fun b hb => by
      have hp' : b.1 ∈ d.1 ∧ ZFSet.pair b.1 a ∈ r.1 := (pred_iff _).1 hb
      exact ih b.1 hp'.1 hp'.2)
  let h := ZFSet.sUnion c.1
  have hh : h ∈ W := M.union_mem c.2
  have hpartial : PartialCollapse d.1 r.1 h := partialCollapse_union (fun g hg => by
    obtain ⟨_,_,hg'⟩ := hgood ⟨g,M.transitive c.2 hg⟩ hg
    exact hg'.1)
  have hex (b : ZFSet) (hb : b ∈ pred) : ∃ y, ZFSet.pair b y ∈ h := by
    obtain ⟨g,hg,_,y,hy⟩ := hc ⟨b,M.transitive hp hb⟩ hb
    exact ⟨y,ZFSet.mem_sUnion_of_mem hy hg⟩
  let bound := ZFSet.sUnion (ZFSet.sUnion h)
  let Y := bound.sep (fun z => ∃ b ∈ pred, ZFSet.pair b z ∈ h)
  have mkY (z : ZFSet) : z ∈ Y ↔ ∃ b ∈ pred, ZFSet.pair b z ∈ h := by
    rw [show Y = _ from rfl,ZFSet.mem_sep]
    refine ⟨And.right,fun H => ⟨?_,H⟩⟩
    obtain ⟨b,_,he⟩ := H
    exact ZFSet.mem_sUnion_of_mem (ZFSet.mem_pair.2 (Or.inr rfl))
      (ZFSet.mem_sUnion_of_mem (ZFSet.mem_pair.2 (Or.inr rfl) : ({b,z} : ZFSet) ∈ ZFSet.pair b z) he)
  have hY : Y ∈ W := M.toSeparation.sep_mem M.transitive
    (exIn (Sum.inr true) fun i b => hasEdge (i (Sum.inr false)) b (i (Sum.inl ())))
    (Bool.rec (⟨h,hh⟩ : W) ⟨pred,hp⟩) (M.union_mem (M.union_mem hh)) _ (by
      intro z _
      simp only [realize_exIn M.transitive,realize_hasEdge M.transitive,extend,Sum.elim_inl,Sum.elim_inr,exists_prop])
  let g := insert (ZFSet.pair a Y) h
  refine ⟨⟨g,M.insert_mem (M.pairCode_mem A.2 hY) hh⟩,?_,Y,ZFSet.mem_insert_iff.2 (Or.inl rfl)⟩
  intro b hb y hby
  rcases ZFSet.mem_insert_iff.1 hby with he | old
  · obtain ⟨hb',hy'⟩ := ZFSet.pair_inj.1 he
    subst b y
    constructor
    · intro z hz
      obtain ⟨t,ht,he⟩ := (mkY z).1 hz
      exact ⟨t,((pred_iff _).1 ht).1,((pred_iff _).1 ht).2,ZFSet.mem_insert_iff.2 (Or.inr he)⟩
    · intro t ht htb
      have hp' : t ∈ pred := (pred_iff _).2 ⟨ht,htb⟩
      obtain ⟨z,hz⟩ := hex t hp'
      exact ⟨z,(mkY z).2 ⟨t,hp',hz⟩,ZFSet.mem_insert_iff.2 (Or.inr hz)⟩
  · obtain ⟨h₁,h₂⟩ := hpartial b hb y old
    constructor
    · intro z hz
      obtain ⟨t,ht,hba,he⟩ := h₁ z hz
      exact ⟨t,ht,hba,ZFSet.mem_insert_iff.2 (Or.inr he)⟩
    · intro t ht hba
      obtain ⟨z,hz,he⟩ := h₂ t ht hba
      exact ⟨z,hz,ZFSet.mem_insert_iff.2 (Or.inr he)⟩

/-- A well-founded relation in the model has its recursively defined collapse graph in the model.
Extensionality of the relation is unnecessary for the recursion. -/
theorem ZFMinus.collapse_graph_mem (M : ZFMinus W) {I : Type u} (v : I → ZFSet.{u})
    (hd : ZFSet.range v ∈ W) {r : I → I → Prop} (wf : WellFounded r) (R : W)
    (hr : ∀ a b, ZFSet.pair (v a) (v b) ∈ R.1 ↔ r a b) :
    graph v (collapse r wf) ∈ W := by
  let d : W := ⟨ZFSet.range v,hd⟩
  have partialAt (a : I) :
      ∃ g : W, PartialCollapse d.1 R.1 g.1 ∧ ∃ y, ZFSet.pair (v a) y ∈ g.1 := by
    induction a using wf.induction with
    | h a ih =>
      apply partialCollapse_step M d R _ (ZFSet.mem_range.2 ⟨a,rfl⟩)
      intro b hb hba
      obtain ⟨b,rfl⟩ := ZFSet.mem_range.1 hb
      exact ih b ((hr b a).1 hba)
  let φ := isPartialCollapse (Sum.inr (Sum.inr true)) (Sum.inr (Sum.inr false)) (Sum.inr (Sum.inl ())) ⊓
    hasLabel (Sum.inr (Sum.inl ())) (Sum.inl ())
  obtain ⟨c,hc,hgood⟩ := strong_collection M.transitive M.toSeparation M.toCollection φ (Bool.rec R d) d
    (fun b g => PartialCollapse d.1 R.1 g.1 ∧ ∃ y, ZFSet.pair b.1 y ∈ g.1)
    (fun _ _ => by simp only [φ,Language.Formula.realize_inf,realize_isPartialCollapse M.transitive,
      realize_hasLabel M.transitive,Sum.elim_inl,Sum.elim_inr])
    (fun b hb => by
      obtain ⟨a,he⟩ := ZFSet.mem_range.1 hb
      change ∃ g : W, PartialCollapse d.1 R.1 g.1 ∧ ∃ y, ZFSet.pair b.1 y ∈ g.1
      rw [← he]; exact partialAt a)
  let g := ZFSet.sUnion c.1
  have hg : g ∈ W := M.union_mem c.2
  have partialG : PartialCollapse d.1 R.1 g := partialCollapse_union (fun t ht => by
    obtain ⟨_,_,h,_⟩ := hgood ⟨t,M.transitive c.2 ht⟩ ht
    exact h)
  have eqVal (a : I) : ∀ y, ZFSet.pair (v a) y ∈ g → y = collapse r wf a := by
    induction a using wf.induction with
    | h a ih =>
      intro y hpair
      obtain ⟨h₁,h₂⟩ := partialG (v a) (ZFSet.mem_range.2 ⟨a,rfl⟩) y hpair
      apply ZFSet.ext; intro z; rw [mem_collapse]
      constructor
      · intro hz
        obtain ⟨b,hb,he,hz'⟩ := h₁ z hz
        obtain ⟨b,rfl⟩ := ZFSet.mem_range.1 hb
        exact ⟨b,(hr b a).1 he,(ih b ((hr b a).1 he) z hz').symm⟩
      · rintro ⟨b,hba,rfl⟩
        obtain ⟨z,hz,he⟩ := h₂ (v b) (ZFSet.mem_range.2 ⟨b,rfl⟩) ((hr b a).2 hba)
        exact ih b hba z he ▸ hz
  have totalG (a : I) : ZFSet.pair (v a) (collapse r wf a) ∈ g := by
    obtain ⟨t,ht,_,y,hy⟩ := hc ⟨v a,M.transitive hd (ZFSet.mem_range.2 ⟨a,rfl⟩)⟩ (ZFSet.mem_range.2 ⟨a,rfl⟩)
    have he : ZFSet.pair (v a) y ∈ g := ZFSet.mem_sUnion_of_mem hy ht
    exact eqVal a y he ▸ he
  let ψ : Fml (Unit ⊕ Unit) := exIn (Sum.inr ()) fun i a =>
    (allSets fun j y => (isPair (j (i (Sum.inl ()))) (j a) y).not).not
  have hgraph := M.toSeparation.sep_mem M.transitive ψ (fun _ => d) hg
    (fun t => ∃ a ∈ d.1, ∃ y, t = ZFSet.pair a y) (by
      intro t ht
      simp only [ψ,realize_exIn M.transitive,realize_allSets,Language.Formula.realize_not,
        realize_isPair M.transitive,extend,Sum.elim_inl,Sum.elim_inr,not_forall,not_not,exists_prop]
      exact ⟨fun ⟨a,ha,y,he⟩ => ⟨a,ha,y.1,he⟩,fun ⟨a,ha,y,he⟩ =>
        ⟨a,ha,⟨y,(coordinates_mem M.transitive hg (he ▸ ht)).2⟩,he⟩⟩)
  have he : g.sep (fun t => ∃ a ∈ d.1, ∃ y, t = ZFSet.pair a y) = graph v (collapse r wf) := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_sep,graph,ZFSet.mem_range]
    constructor
    · rintro ⟨hz,b,hb,y,rfl⟩
      obtain ⟨a,rfl⟩ := ZFSet.mem_range.1 hb
      exact ⟨a,congrArg (ZFSet.pair (v a)) (eqVal a y hz).symm⟩
    · rintro ⟨a,rfl⟩
      exact ⟨totalG a,v a,ZFSet.mem_range.2 ⟨a,rfl⟩,_,rfl⟩
  exact he ▸ hgraph

theorem ZFCMinus.insert_mem (M : ZFCMinus W) {x a : ZFSet.{u}} (hx : x ∈ W) (ha : a ∈ W) :
    insert x a ∈ W := M.toZFMinus.insert_mem hx ha

theorem ZFCMinus.pairCode_mem (M : ZFCMinus W) {x y : ZFSet.{u}} (hx : x ∈ W) (hy : y ∈ W) :
    ZFSet.pair x y ∈ W := M.toZFMinus.pairCode_mem hx hy

theorem ZFCMinus.collapse_graph_mem (M : ZFCMinus W) {I : Type u} (v : I → ZFSet.{u})
    (hd : ZFSet.range v ∈ W) {r : I → I → Prop} (wf : WellFounded r) (R : W)
    (hr : ∀ a b, ZFSet.pair (v a) (v b) ∈ R.1 ↔ r a b) :
    graph v (collapse r wf) ∈ W := M.toZFMinus.collapse_graph_mem v hd wf R hr

theorem ZFCMinus.collapseClosed (M : ZFCMinus W) {I : Type u} (v : I → ZFSet.{u}) (hv : Function.Injective v) :
    CollapseClosed W v := by
  intro S hS r wf _ hR
  let w (x : S) := v x
  have hw : Function.Injective w := hv.comp Subtype.val_injective
  apply M.collapse_graph_mem w hS wf ⟨_,hR⟩
  intro a b
  exact val_mem_subsetCode (prodCode_injective hw hw) (a := (a,b))


end
end Forcing.SetFormula
