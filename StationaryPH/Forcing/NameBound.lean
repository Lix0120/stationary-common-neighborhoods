import StationaryPH.Forcing.HereditaryBound
import StationaryPH.Forcing.CanonicalNames

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {K I J : Type u} {v : K → ZFSet.{u}}

/-- An indexing by a subset of K whose graph is in the model. -/
structure Enumeration (M : Set ZFSet.{u}) (v : K → ZFSet.{u}) {I : Type u} (f : I → ZFSet.{u}) where
  index : I ↪ K
  graph_mem : graph (v ∘ index) f ∈ M

namespace Enumeration

theorem domain_mem (modM : ZFCMinus M) {f : I → ZFSet.{u}} (F : Enumeration M v f) :
    ZFSet.range (v ∘ F.index) ∈ M := by
  have h := modM.termImage_mem F.graph_mem (Term.first .input)
  simpa only [firstCoord_pair] using h

theorem range_mem (modM : ZFCMinus M) {f : I → ZFSet.{u}} (F : Enumeration M v f) :
    ZFSet.range f ∈ M := by
  simpa only [graphRange_graph] using modM.separationReplacement.range_mem F.graph_mem

def single (modM : ZFCMinus M) {x : ZFSet.{u}} (hx : x ∈ M) (a : K) (ha : v a ∈ M) :
    Enumeration M v (fun _ : PUnit.{u+1} => x) where
  index := ⟨fun _ => a,fun _ _ _ => Subsingleton.elim _ _⟩
  graph_mem := by
    have hsing : ({ZFSet.pair (v a) x} : ZFSet) ∈ M := by
      simpa using modM.pair_mem (modM.pairCode_mem ha hx) (modM.pairCode_mem ha hx)
    convert hsing using 1
    apply ZFSet.ext; intro z
    rw [graph,ZFSet.mem_range,ZFSet.mem_singleton]
    exact ⟨fun ⟨_,he⟩ => he.symm,fun he => ⟨PUnit.unit,he.symm⟩⟩

def map (modM : ZFCMinus M) {f g : I → ZFSet.{u}} (F : Enumeration M v f)
    (tg : Term M f g) : Enumeration M v g where
  index := F.index
  graph_mem := by
    let b (i : I) := ZFSet.pair (v (F.index i)) (f i)
    have h₁ : Term M b (v ∘ F.index) := by simpa only [b,firstCoord_pair] using (Term.input (W := M) (v := b)).first
    have h₂ : Term M b f := by simpa only [b,secondCoord_pair] using (Term.input (W := M) (v := b)).second
    exact modM.termImage_mem F.graph_mem (h₁.pair (tg.subst id h₂))

variable (modM : ZFCMinus M) (hv : Function.Injective v) (e : K × K ≃ K)
    (he : graph (prodCode v v) (v ∘ e) ∈ M)

include hv he in
private theorem pair_term {A : Type u} {z : A → ZFSet.{u}} {a b : A → K}
    (ta : Term M z (v ∘ a)) (tb : Term M z (v ∘ b)) : Term M z (fun i => v (e (a i,b i))) := by
  have ht := Term.app (.param he) (ta.pair tb)
  have eqn (i : A) : valueAt (graph (prodCode v v) (v ∘ e)) (ZFSet.pair ((v ∘ a) i) ((v ∘ b) i)) =
      v (e (a i,b i)) := valueAt_graph (prodCode_injective hv hv) (a i,b i)
  simpa only [eqn] using ht

include modM hv he in
private theorem tag_graph {f : I → ZFSet.{u}} (F : Enumeration M v f) (a : K) (ha : v a ∈ M) :
    graph (fun i => v (e (a,F.index i))) f ∈ M := by
  let b (i : I) := ZFSet.pair (v (F.index i)) (f i)
  have h₁ : Term M b (v ∘ F.index) := by simpa only [b,firstCoord_pair] using (Term.input (W := M) (v := b)).first
  have h₂ : Term M b f := by simpa only [b,secondCoord_pair] using (Term.input (W := M) (v := b)).second
  exact modM.termImage_mem F.graph_mem ((pair_term hv e he (a := fun _ => a) (.param ha) h₁).pair h₂)

def sum {f : I → ZFSet.{u}} {g : J → ZFSet.{u}}
    (a b : K) (hab : a ≠ b) (ha : v a ∈ M) (hb : v b ∈ M)
    (F : Enumeration M v f) (G : Enumeration M v g) : Enumeration M v (Sum.elim f g) where
  index := ⟨Sum.elim (fun i => e (a,F.index i)) (fun j => e (b,G.index j)),by
    rintro (i | j) (i' | j') h
    · exact congrArg Sum.inl (F.index.injective (Prod.mk.inj (e.injective h)).2)
    · exact (hab (Prod.mk.inj (e.injective h)).1).elim
    · exact (hab (Prod.mk.inj (e.injective h)).1.symm).elim
    · exact congrArg Sum.inr (G.index.injective (Prod.mk.inj (e.injective h)).2)⟩
  graph_mem := by
    have h := union_mem_model modM.separationReplacement (tag_graph modM hv e he F a ha) (tag_graph modM hv e he G b hb)
    convert h using 1
    apply ZFSet.ext; intro z; simp only [graph,ZFSet.mem_range,ZFSet.mem_union]
    exact ⟨fun ⟨i,hi⟩ => by cases i with
      | inl j => exact Or.inl ⟨j,hi⟩
      | inr j => exact Or.inr ⟨j,hi⟩,
      fun h => h.elim (fun ⟨i,h⟩ => ⟨Sum.inl i,h⟩) (fun ⟨j,h⟩ => ⟨Sum.inr j,h⟩)⟩

def prod {f : I → ZFSet.{u}} {g : J → ZFSet.{u}} (F : Enumeration M v f) (G : Enumeration M v g) :
    Enumeration M v (prodCode f g) where
  index := (Function.Embedding.prodMap F.index G.index).trans e.toEmbedding
  graph_mem := by
    let x (i : I) := ZFSet.pair (v (F.index i)) (f i)
    let y (j : J) := ZFSet.pair (v (G.index j)) (g j)
    let z := prodCode x y
    have hz : ZFSet.range z ∈ M := (range_prodCode x y).symm ▸ modM.prod_mem F.graph_mem G.graph_mem
    have h₁ : Term M z (fun p => v (F.index p.1)) := by
      simpa only [z,prodCode,x,firstCoord_pair] using (Term.input (W := M) (v := z)).first.first
    have h₂ : Term M z (fun p => v (G.index p.2)) := by
      simpa only [z,prodCode,y,secondCoord_pair,firstCoord_pair] using (Term.input (W := M) (v := z)).second.first
    have u₁ : Term M z (fun p => f p.1) := by
      simpa only [z,prodCode,x,firstCoord_pair,secondCoord_pair] using (Term.input (W := M) (v := z)).first.second
    have u₂ : Term M z (fun p => g p.2) := by
      simpa only [z,prodCode,y,secondCoord_pair] using (Term.input (W := M) (v := z)).second.second
    exact modM.termImage_mem hz ((pair_term hv e he h₁ h₂).pair (u₁.pair u₂))

include modM in
theorem hereditary [LinearOrder K] [WellFoundedLT K] {f : I → ZFSet.{u}}
    (F : Enumeration M (ordinalValue (K := K)) f) (x : ZFSet.{u}) (hx : ∃ i, f i = x)
    (ht : ∀ i z, z ∈ f i → ∃ j, f j = z) : Hereditary M (ordinalValue (K := K)) x := by
  let S := Set.range F.index
  let b : I ≃ S := Equiv.ofInjective F.index F.index.injective
  let g (a : S) := f (b.symm a)
  have hv (a : S) : F.index (b.symm a) = a.val := congrArg Subtype.val (b.apply_symm_apply a)
  have hS : subsetCode ordinalValue S = ZFSet.range (ordinalValue ∘ F.index) := by
    apply ZFSet.ext; intro z; rw [mem_subsetCode,ZFSet.mem_range]
    exact ⟨fun ⟨_,⟨i,rfl⟩,he⟩ => ⟨i,he⟩,fun ⟨i,he⟩ => ⟨F.index i,⟨i,rfl⟩,he⟩⟩
  have hgraph : graph (fun a : S => ordinalValue a.val) g = graph (ordinalValue ∘ F.index) f := by
    apply ZFSet.ext; intro z; simp only [graph,ZFSet.mem_range]
    exact ⟨fun ⟨a,he⟩ => ⟨b.symm a,by simpa only [Function.comp_apply,hv] using he⟩,
      fun ⟨i,he⟩ => ⟨b i,by simpa only [g,Equiv.symm_apply_apply] using he⟩⟩
  apply hereditary_of_surjection modM.toSeparation modM.separationReplacement S
    (hS ▸ F.domain_mem modM) g (hgraph ▸ F.graph_mem)
  · obtain ⟨i,hi⟩ := hx
    exact ⟨b i,by simpa only [g,Equiv.symm_apply_apply] using hi⟩
  · intro a z hz
    obtain ⟨i,hi⟩ := ht _ z hz
    exact ⟨b i,by simpa only [g,Equiv.symm_apply_apply] using hi⟩

end Enumeration
theorem ZFCMinus.checkGraph_mem {P : Type u} [Top P] (modM : ZFCMinus M) (w : P → ZFSet.{u})
    (ht : w ⊤ ∈ M) (v : K → ZFSet.{u}) (hv : ZFSet.range v ∈ M) :
    graph v (fun i => (check (v i)).code w) ∈ M := by
  let c (i : K) := (check (v i)).code w
  let U := ZFSet.range v
  let V := ZFSet.range c
  have hV := modM.checkImage_mem (w := w) ht v hv
  let φ : Fml (Unit ⊕ Fin 3) := exIn (Sum.inr 0) fun i a => exIn (i (Sum.inr 1)) fun j b =>
    isPair (j (i (Sum.inl ()))) (j a) b ⊓ isCheck (j a) b (j (i (Sum.inr 2)))
  let ρ : Fin 3 → M := ![⟨U,hv⟩,⟨V,hV⟩,⟨w ⊤,ht⟩]
  have H := modM.toSeparation.sep_mem modM.transitive φ ρ (modM.prod_mem hv hV)
    (fun z => z ∈ graph v c) (by
      intro z _
      simp only [φ,realize_exIn modM.transitive,Language.Formula.realize_inf,realize_isPair modM.transitive,
        extend,Sum.elim_inl,Sum.elim_inr]
      constructor
      · rintro ⟨a,ha,b,hb,he,hc⟩
        have heq := (realize_isCheck_iff modM _ _ _ _ w rfl).1 hc
        change b = (check a).code w at heq
        obtain ⟨k,rfl⟩ := ZFSet.mem_range.1 ha
        exact ZFSet.mem_range.2 ⟨k,(congrArg (ZFSet.pair (v k)) heq.symm).trans he.symm⟩
      · intro hg
        obtain ⟨k,he⟩ := ZFSet.mem_range.1 hg
        refine ⟨v k,ZFSet.mem_range.2 ⟨k,rfl⟩,c k,ZFSet.mem_range.2 ⟨k,rfl⟩,he.symm,?_⟩
        exact (realize_isCheck_iff modM _ _ _ _ w rfl).2 rfl)
  have he : (ZFSet.prod U V).sep (fun z => z ∈ graph v c) = graph v c := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_sep]
    refine ⟨And.right,fun hz => ⟨?_,hz⟩⟩
    obtain ⟨k,rfl⟩ := ZFSet.mem_range.1 hz
    exact ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_range.2 ⟨k,rfl⟩,ZFSet.mem_range.2 ⟨k,rfl⟩⟩
  change graph v c ∈ M
  exact he ▸ H

/-- The rectangle of tags in (3.1) is in the ground model's H(κ⁺).
The enumeration uses the ordinal pairing, the check names, and a transitive
enumeration witnessing the hereditary size of the forcing. -/
theorem checkRectangle_hereditary {P : Type u} [Top P] [LinearOrder K] [WellFoundedLT K] [Nontrivial K]
    (modM : ZFCMinus M) (w : P → ZFSet.{u}) (hκ : ZFSet.range (ordinalValue (K := K)) ∈ M)
    (e : K × K ≃ K) (he : graph (prodCode ordinalValue ordinalValue) (ordinalValue ∘ e) ∈ M)
    (hP : Hereditary M (ordinalValue (K := K)) (ZFSet.range w)) :
    Hereditary M (ordinalValue (K := K))
      (ZFSet.prod (ZFSet.range (fun a : K => (check (ordinalValue a)).code w)) (ZFSet.range w)) := by
  obtain ⟨S,_,p,_,hg,⟨j₀,hj₀⟩,htrans⟩ := hP
  let v := ordinalValue (K := K)
  let c (i : K) := (check (v i)).code w
  have hp (q : P) : ∃ j, p j = w q := htrans j₀ _ (hj₀ ▸ ZFSet.mem_range.2 ⟨q,rfl⟩)
  let E : Enumeration M v p := ⟨Function.Embedding.subtype _,hg⟩
  have hW : ZFSet.range w ∈ M := modM.transitive (E.range_mem modM) (ZFSet.mem_range.2 ⟨j₀,hj₀⟩)
  have htop := modM.transitive hW (ZFSet.mem_range.2 (⟨⊤,rfl⟩ : ∃ q, w q = w ⊤))
  let C : Enumeration M v c := ⟨Function.Embedding.refl _,modM.checkGraph_mem w htop v hκ⟩
  let D := C.prod modM ordinalValue_injective e he E
  let s (i : K) : ZFSet := {c i}
  let u (x : K × S) : ZFSet := {c x.1,p x.2}
  have hs : Term M c s := by simpa [s] using (Term.input (W := M) (v := c)).upair .input
  have hu : Term M (prodCode c p) u := by
    simpa only [u,prodCode,firstCoord_pair,secondCoord_pair] using
      ((Term.input (W := M) (v := prodCode c p)).first.upair (Term.input (W := M) (v := prodCode c p)).second)
  let X := ZFSet.prod (ZFSet.range c) (ZFSet.range w)
  have hX : X ∈ M := modM.prod_mem (C.range_mem modM) hW
  obtain ⟨a,b,hab⟩ := exists_pair_ne K
  have hv (i : K) : v i ∈ M := modM.transitive hκ (ZFSet.mem_range.2 ⟨i,rfl⟩)
  let join {A B : Type u} {g : A → ZFSet.{u}} {h : B → ZFSet.{u}}
      (F : Enumeration M v g) (G : Enumeration M v h) : Enumeration M v (Sum.elim g h) :=
    Enumeration.sum modM ordinalValue_injective e he a b hab (hv a) (hv b) F G
  let L := PUnit.{u+1} ⊕ S ⊕ K ⊕ K ⊕ (K × S) ⊕ (K × S)
  let f : L → ZFSet.{u} := Sum.elim (fun _ => X) (Sum.elim p (Sum.elim c (Sum.elim s (Sum.elim u (prodCode c p)))))
  let F : Enumeration M v f := join (Enumeration.single modM hX a (hv a)) (join E (join C (join
    (C.map modM hs) (join (D.map modM hu) D))))
  have hpair (i : K) (j : S) : ∃ l, f l = ZFSet.pair (c i) (p j) :=
    ⟨.inr (.inr (.inr (.inr (.inr (i,j))))),rfl⟩
  have hval (i : K) : ∃ l, f l = c i := ⟨.inr (.inr (.inl i)),rfl⟩
  have hcond (j : S) : ∃ l, f l = p j := ⟨.inr (.inl j),rfl⟩
  apply F.hereditary modM X ⟨.inl .unit,rfl⟩
  rintro (_ | j | i | i | ⟨i,j⟩ | ⟨i,j⟩) z hz
  · obtain ⟨x,hx,y,hy,rfl⟩ := ZFSet.mem_prod.1 hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hx
    obtain ⟨q,rfl⟩ := ZFSet.mem_range.1 hy
    obtain ⟨j,hj⟩ := hp q
    exact hj ▸ hpair i j
  · obtain ⟨j',rfl⟩ := htrans j z hz
    exact hcond j'
  · obtain ⟨z',hz',rfl⟩ := (mem_code_check w (v i) z).1 hz
    obtain ⟨i',_,rfl⟩ := mem_ordinalValue_iff.1 hz'
    obtain ⟨j,hj⟩ := hp ⊤
    exact hj ▸ hpair i' j
  · exact (ZFSet.mem_singleton.1 hz).symm ▸ hval i
  · rcases ZFSet.mem_pair.1 hz with rfl | rfl
    · exact hval i
    · exact hcond j
  · rcases ZFSet.mem_pair.1 hz with rfl | rfl
    · exact ⟨.inr (.inr (.inr (.inl i))),rfl⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inl (i,j))))),rfl⟩

end
end Forcing.SetFormula
