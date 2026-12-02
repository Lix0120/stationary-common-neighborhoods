import StationaryPH.Forcing.SequenceDecisions
import StationaryPH.Descent.Distributive

namespace Forcing.SetFormula
open Set Cardinal FirstOrder Extraction.InternalSets InternalDescent
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {P : Type u} [Preorder P] [OrderTop P] {w : P → ZFSet.{u}}
variable {ν : Cardinal.{u}} {G : Set P}

/-- A distributive intersection for the coded deciding relations suffices to recover a sequence in V. -/
theorem PosetIn.sequence_mem_of_intersections (m : PosetIn V w) (v : ZFCMinus V) (hw : Function.Injective w)
    (gen : GenericOver V w G) {δ : Ordinal.{u}} (hdom : ZFSet.range (ordinalValue (K := δ.toType)) ∈ V)
    (intersections : ∀ (R : V) (D : δ.toType → Set P),
      (∀ i p, ZFSet.pair (ordinalValue i) (w p) ∈ R.1 ↔ p ∈ D i) →
      (∀ i, IsLowerSet (D i)) → (∀ i p, ∃ q ≤ p, q ∈ D i) → ∀ q, ∃ t ≤ q, ∀ i, t ∈ D i)
    (f : δ.toType → ZFSet.{u}) (a : ZFSet.{u}) (ha : a ∈ V) (hf : ∀ i, f i ∈ a)
    (hgraph : graph ordinalValue f ∈ extension V w G) : graph ordinalValue f ∈ V := by
  obtain ⟨name,hname,heval⟩ := hgraph
  let τ : internalNames V w := ⟨name,hname⟩
  let d : V := ⟨_,hdom⟩
  let ind (i : δ.toType) : V := ⟨ordinalValue i,v.transitive hdom (ZFSet.mem_range.2 ⟨i,rfl⟩)⟩
  have hInd (i : δ.toType) : (ind i).1 ∈ d.1 := ZFSet.mem_range.2 ⟨i,rfl⟩
  obtain ⟨R,hR⟩ := deciding_relation m v hw d ⟨a,ha⟩ τ
  let D (i : δ.toType) := {q : P | Decides name a (ordinalValue i) q}
  let S := {q : P | ∀ i, q ∈ D i}
  have hS : subsetCode w S ∈ V := by
    let φ : Fml (Unit ⊕ Bool) := allIn (.inr false) fun j x => hasEdge (j (.inr true)) x (j (.inl ()))
    apply m.subset_mem_of_formula v φ (Bool.rec d R)
    intro q; simp only [φ,realize_allIn v.transitive,realize_hasEdge v.transitive,extend,Sum.elim_inl,Sum.elim_inr]
    constructor
    · intro h i; exact (hR (ind i) (hInd i) q).1 (h _ (hInd i))
    · intro h z hz; obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hz
      exact (hR (ind i) (hInd i) q).2 (h i)
  have dense := intersections R D (fun i p => hR (ind i) (hInd i) p)
    (fun i => decides_lower name a _) (fun i => decides_dense name a _)
  obtain ⟨p,hp,dec⟩ := gen.meets S hS dense
  have truth (z : ZFSet.{u}) (hz : z ∈ V) : z ∈ graph ordinalValue f ↔ ∃ r ∈ G, (check z).ForcesMem name r := by
    have H := gen.atomic_mem_iff v.separationReplacement.toSetOperations (m.atomicDefinability v hw)
      (v.checkCode_mem w (m.conditions ⊤) hz) hname
    rwa [val_check (gen.top_mem m),heval] at H
  have actual (i : δ.toType) : (check (ZFSet.pair (ordinalValue i) (f i))).ForcesMem name p := by
    have ht := truth (ZFSet.pair (ordinalValue i) (f i)) (v.pairCode_mem (ind i).2 (v.transitive ha (hf i)))
    rcases dec i with ⟨y,hy,h⟩|none
    · have he := (truth _ (v.pairCode_mem (ind i).2 (v.transitive ha hy))).2 ⟨p,hp,h⟩
      obtain ⟨j,hi,hj⟩ := pair_mem_graph.1 he
      have ey : f i = y := ordinalValue_injective hi ▸ hj
      exact ey.symm ▸ h
    · obtain ⟨q,hq,hh⟩ := ht.1 (pair_mem_graph.2 ⟨i,rfl,rfl⟩)
      obtain ⟨r,_,hr,hs⟩ := gen.dir p hp q hq
      exact (none r hr ⟨f i,hf i,Name.forcesMem_mono hs hh⟩).elim
  obtain ⟨L,hL,entries⟩ := entry_relation m v hw d ⟨a,ha⟩ τ p
  have eq : L.1 = graph ordinalValue f := by
    apply ZFSet.ext; intro z
    constructor
    · intro hz
      obtain ⟨x,hx,y,hy,rfl⟩ := ZFSet.mem_prod.1 (hL hz)
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hx
      let Y : V := ⟨y,v.transitive ha hy⟩
      have h := (entries (ind i) Y (hInd i) hy).1 hz
      exact (truth _ (v.pairCode_mem (ind i).2 Y.2)).2 ⟨p,hp,h⟩
    · intro hz; obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hz
      exact (entries (ind i) ⟨f i,v.transitive ha (hf i)⟩ (hInd i) (hf i)).2 (actual i)
  exact eq ▸ L.2

/-- Internal closure adds no sequences of ground elements with domain δ in V, for δ < ν. -/
theorem PosetIn.sequence_mem_of_internalClosure (m : PosetIn V w) (v : ZFCMinus V) (hw : Function.Injective w)
    (gen : GenericOver V w G) (cl : InternallyClosed V w ν) {δ : Ordinal.{u}} (hd : δ < ν.ord)
    (hdom : ZFSet.range (ordinalValue (K := δ.toType)) ∈ V)
    (f : δ.toType → ZFSet.{u}) (a : ZFSet.{u}) (ha : a ∈ V) (hf : ∀ i, f i ∈ a)
    (hgraph : graph ordinalValue f ∈ extension V w G) : graph ordinalValue f ∈ V :=
  m.sequence_mem_of_intersections v hw gen hdom (m.internallyDistributive v hw cl hd hdom) f a ha hf hgraph

/-- A <ν-distributive poset adds no sequences of length less than ν into a ground set. -/
theorem PosetIn.sequence_mem_of_distributive (m : PosetIn V w) (v : ZFCMinus V) (hw : Function.Injective w)
    (gen : GenericOver V w G) (dis : Descent.Distributive ν P) (hν : ZFSet.range (ordinalValue (K := ν.ord.toType)) ∈ V)
    (δ : Ordinal.{u}) (hd : δ < ν.ord) (f : δ.toType → ZFSet.{u}) (a : ZFSet.{u}) (ha : a ∈ V)
    (hf : ∀ i, f i ∈ a) (hgraph : graph ordinalValue f ∈ extension V w G) : graph ordinalValue f ∈ V := by
  have hdom : ZFSet.range (ordinalValue (K := δ.toType)) ∈ V := by
    rw [range_ordinalValue_principal (Ordinal.principalSegToType hd)]
    exact v.transitive hν (ZFSet.mem_range.2 ⟨_,rfl⟩)
  exact m.sequence_mem_of_intersections v hw gen hdom
    (fun _ D _ op dense => dis δ.toType ((mk_toType δ).trans_lt (lt_ord.1 hd)) D op dense) f a ha hf hgraph

/-- For a poset internally <ν-closed in V, every sequence into a ground set of length δ < ν in V[G] is in V. -/
theorem PosetIn.sequence_mem_of_internallyClosed (m : PosetIn V w) (v : ZFCMinus V) (hw : Function.Injective w)
    (gen : GenericOver V w G) (cl : InternallyClosed V w ν) (hν : ZFSet.range (ordinalValue (K := ν.ord.toType)) ∈ V)
    (δ : Ordinal.{u}) (hd : δ < ν.ord) (f : δ.toType → ZFSet.{u}) (a : ZFSet.{u}) (ha : a ∈ V)
    (hf : ∀ i, f i ∈ a) (hgraph : graph ordinalValue f ∈ extension V w G) : graph ordinalValue f ∈ V := by
  let e := Ordinal.principalSegToType hd
  apply m.sequence_mem_of_internalClosure v hw gen cl hd _ f a ha hf hgraph
  rw [range_ordinalValue_principal e]
  exact v.transitive hν (ZFSet.mem_range.2 ⟨e.top,rfl⟩)

end
end Forcing.SetFormula
