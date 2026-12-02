import StationaryPH.InternalCodes

namespace Extraction.InternalSets
open Set
universe u
noncomputable section
variable {K L : Type u} {W M N : Set ZFSet.{u}}

/-- The transitive collapse map of a well-founded relation on a small type. -/
def collapse (r : K → K → Prop) (h : WellFounded r) : K → ZFSet.{u} :=
  h.fix fun a prev => ZFSet.range fun b : {b // r b a} => prev b.1 b.2

@[simp] theorem mem_collapse {r : K → K → Prop} (h : WellFounded r) (a : K) (z : ZFSet.{u}) :
    z ∈ collapse r h a ↔ ∃ b, r b a ∧ collapse r h b = z := by
  rw [show collapse r h a = ZFSet.range (fun b : {b // r b a} => collapse r h b.1)
    from WellFounded.fix_eq _ _ _]
  simp [ZFSet.mem_range]

/-- On a transitive range, the map used to compute membership is the collapse. -/
theorem collapse_eq {r : K → K → Prop} (h : WellFounded r) (f : K → ZFSet.{u})
    (hr : ∀ a b, r a b ↔ f a ∈ f b)
    (ht : ∀ a z, z ∈ f a → ∃ b, f b = z) (a : K) : collapse r h a = f a := by
  induction a using h.induction with
  | h a ih =>
    apply ZFSet.ext
    intro z
    rw [mem_collapse]
    constructor
    · rintro ⟨b,hb,rfl⟩; rw [ih b hb]; exact (hr _ _).1 hb
    · intro hz
      obtain ⟨b,rfl⟩ := ht a z hz
      have hb := (hr b a).2 hz
      exact ⟨b,hb,ih b hb⟩

/-- A set of hereditary size at most |K| in the class. The graph in the class
is a bijection from an internal subset of K onto a transitive set containing x. -/
def Hereditary (W : Set ZFSet.{u}) (v : K → ZFSet.{u}) (x : ZFSet.{u}) : Prop :=
  ∃ S : Set K, subsetCode v S ∈ W ∧ ∃ f : S → ZFSet.{u}, Function.Injective f ∧
    graph (fun a : S => v a) f ∈ W ∧ (∃ a, f a = x) ∧ ∀ a z, z ∈ f a → ∃ b, f b = z

/-- The external and internal transitive set used in the definition of hereditary size. -/
theorem hereditary_iff {v : K → ZFSet.{u}} (hW : SetOperations W) {x : ZFSet.{u}} :
    Hereditary W v x ↔ ∃ t ∈ W, t.IsTransitive ∧ x ∈ t ∧
      ∃ S : Set K, subsetCode v S ∈ W ∧ ∃ f : S → ZFSet.{u}, Function.Injective f ∧
      ZFSet.range f = t ∧ graph (fun a : S => v a) f ∈ W := by
  constructor
  · rintro ⟨S,hS,f,hf,hg,hx,ht⟩
    have hi := hW.range_mem hg
    rw [graphRange_graph] at hi
    refine ⟨_,hi,?_,ZFSet.mem_range.2 hx,S,hS,f,hf,rfl,hg⟩
    rintro _ hz y hy
    obtain ⟨a,rfl⟩ := ZFSet.mem_range.1 hz
    exact ZFSet.mem_range.2 (ht a y hy)
  · rintro ⟨_,_,ht,hx,S,hS,f,hf,rfl,hg⟩
    exact ⟨S,hS,f,hf,hg,ZFSet.mem_range.1 hx,fun a _ h =>
      ZFSet.mem_range.1 (ht _ (ZFSet.mem_range.2 ⟨a,rfl⟩) h)⟩

/-- Closure under the Mostowski collapse of well-founded extensional relations in the class. -/
def CollapseClosed (W : Set ZFSet.{u}) (v : K → ZFSet.{u}) : Prop :=
  ∀ S : Set K, subsetCode v S ∈ W → ∀ (r : S → S → Prop) (h : WellFounded r),
    (∀ a b, (∀ z, r z a ↔ r z b) → a = b) →
    subsetCode (prodCode (fun a : S => v a) (fun a : S => v a)) {p | r p.1 p.2} ∈ W →
    graph (fun a : S => v a) (collapse r h) ∈ W

/-- The same subsets of the given set of ordinals. -/
def SameSubsets (v : K → ZFSet.{u}) (M N : Set ZFSet.{u}) : Prop :=
  ∀ S : Set K, subsetCode v S ∈ M ↔ subsetCode v S ∈ N

theorem subsetCode_image (v : L → ZFSet.{u}) (g : K → L) (S : Set K) :
    subsetCode v (g '' S) = ZFSet.range (fun x : S => v (g x)) := by
  apply ZFSet.ext
  intro x
  simp [mem_subsetCode,ZFSet.mem_range]

/-- An injection in the class preserves internality of subsets in both directions. -/
theorem mem_image_iff {v : K → ZFSet.{u}} {w : L → ZFSet.{u}} (hW : SeparationReplacement W)
    (hv : Function.Injective v) (hw : Function.Injective w) (g : K ↪ L)
    (hg : graph v (w ∘ g) ∈ W) (S : Set K) :
    subsetCode w (g '' S) ∈ W ↔ subsetCode v S ∈ W := by
  rw [subsetCode_image]
  constructor
  · intro hy
    have h := hW.image_mem hy (Term.inv (.param hg) .input)
    change ZFSet.range (fun a : S => v a) ∈ W
    simpa only [← Function.comp_apply (f := w) (g := g), inverseValueAt_graph (hw.comp g.injective)] using h
  · intro hx
    have h := hW.image_mem (show ZFSet.range (fun a : S => v a) ∈ W from hx)
      (Term.app (.param hg) .input)
    simpa only [valueAt_graph hv,Function.comp_apply] using h

/-- Recoding by an injection whose graph is in both models preserves agreement on subsets. -/
theorem sameSubsets_of_embedding {v : K → ZFSet.{u}} {w : L → ZFSet.{u}}
    (hM : SeparationReplacement M) (hN : SeparationReplacement N)
    (hv : Function.Injective v) (hw : Function.Injective w) (g : K ↪ L)
    (hgM : graph v (w ∘ g) ∈ M) (hgN : graph v (w ∘ g) ∈ N) (hs : SameSubsets w M N) :
    SameSubsets v M N :=
  fun S => (mem_image_iff hM hv hw g hgM S).symm.trans ((hs _).trans (mem_image_iff hN hv hw g hgN S))

private theorem graph_restrict_pair {v : K → ZFSet.{u}} (hW : SeparationReplacement W)
    (hv : Function.Injective v) (e : K × K ≃ K) (he : graph (prodCode v v) (v ∘ e) ∈ W)
    {S : Set K} (hS : subsetCode v S ∈ W) :
    let w := fun a : S => v a
    graph (prodCode w w) (fun a : S × S => v (e (a.1,a.2))) ∈ W := by
  let w (a : S) := v a
  have hp : ZFSet.range (prodCode w w) ∈ W := (range_prodCode w w).symm ▸ hW.prod_mem hS hS
  have h := hW.image_mem hp (Term.pair .input (Term.app (.param he) .input))
  have heval (a : S × S) : valueAt (graph (prodCode v v) (v ∘ e)) (prodCode w w a) =
      v (e (a.1,a.2)) := valueAt_graph (prodCode_injective hv hv) ((a.1 : K),a.2)
  simpa only [heval] using h

theorem transfer_hereditary_of_subsets {v : K → ZFSet.{u}} (hM : SeparationReplacement M)
    (hN : SeparationReplacement N) (hcN : CollapseClosed N v) (hv : Function.Injective v)
    (e : K × K ≃ K) (heM : graph (prodCode v v) (v ∘ e) ∈ M)
    (heN : graph (prodCode v v) (v ∘ e) ∈ N) (hs : ∀ S : Set K, subsetCode v S ∈ M → subsetCode v S ∈ N)
    {x : ZFSet.{u}} (hx : Hereditary M v x) : Hereditary N v x := by
  obtain ⟨S,hS,f,hf,hg,hx,ht⟩ := hx
  have hSN := hs S hS
  let w (a : S) := v a
  have hw : Function.Injective w := hv.comp Subtype.val_injective
  let r (a b : S) := f a ∈ f b
  have hr : WellFounded r := InvImage.wf f ZFSet.mem_wf
  change graph w f ∈ M at hg
  have hrel : ∀ a b, r a b ↔ f a ∈ f b := fun _ _ => Iff.rfl
  have hre (a b : S) (h : ∀ z, r z a ↔ r z b) : a = b := by
    apply hf
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨j,rfl⟩ := ht a z hz
      exact (h j).1 hz
    · intro hz
      obtain ⟨j,rfl⟩ := ht b z hz
      exact (h j).2 hz
  have hR : subsetCode (prodCode w w) {p | r p.1 p.2} ∈ M := by
    have hbase : ZFSet.range (prodCode w w) ∈ M := (range_prodCode w w).symm ▸ hM.prod_mem hS hS
    have hl : Term M (prodCode w w) (fun x => w x.1) := by
      simpa only [prodCode,firstCoord_pair] using (Term.input (W := M) (v := prodCode w w)).first
    have hsnd : Term M (prodCode w w) (fun x => w x.2) := by
      simpa only [prodCode,secondCoord_pair] using (Term.input (W := M) (v := prodCode w w)).second
    exact (by simpa only [valueAt_graph hw] using
      hM.sep_mem hbase (Term.app (.param hg) hl) (Term.app (.param hg) hsnd))
  let g : S × S ↪ K := (Function.Embedding.prodMap (Function.Embedding.subtype _) (Function.Embedding.subtype _)).trans e.toEmbedding
  have hRN := (mem_image_iff hN (prodCode_injective hw hw) hv g (graph_restrict_pair hN hv e heN hSN) _).1
    (hs _ ((mem_image_iff hM (prodCode_injective hw hw) hv g (graph_restrict_pair hM hv e heM hS) _).2 hR))
  have hgN := hcN S hSN r hr hre hRN
  have eqn : collapse r hr = f := funext (collapse_eq hr f hrel ht)
  rw [eqn] at hgN
  exact ⟨S,hSN,f,hf,hgN,hx,ht⟩

/-- The preparatory fact before Lemma 5.2, from common ordinal pairing and
the transitive models' closure under Mostowski collapse. -/
theorem same_hereditary {v : K → ZFSet.{u}} (hM : SeparationReplacement M)
    (hN : SeparationReplacement N) (hcM : CollapseClosed M v) (hcN : CollapseClosed N v)
    (hv : Function.Injective v) (e : K × K ≃ K) (heM : graph (prodCode v v) (v ∘ e) ∈ M)
    (heN : graph (prodCode v v) (v ∘ e) ∈ N) (hs : SameSubsets v M N) (x : ZFSet.{u}) :
    Hereditary M v x ↔ Hereditary N v x :=
  ⟨transfer_hereditary_of_subsets hM hN hcN hv e heM heN (fun S => (hs S).1),
   transfer_hereditary_of_subsets hN hM hcM hv e heN heM (fun S => (hs S).2)⟩

end
end Extraction.InternalSets
