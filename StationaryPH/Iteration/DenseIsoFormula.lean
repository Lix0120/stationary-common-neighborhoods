import StationaryPH.Iteration.DenseGeneric

namespace Forcing.DenseIso
open Set FirstOrder SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {α : Type} {M N : Set ZFSet.{u}} {P Q : Type u} [PartialOrder P] [PartialOrder Q]
variable {w : P → ZFSet.{u}} {v : Q → ZFSet.{u}}

private def rectangleF (g p q : α) : Fml α :=
  allIn g fun i z => exIn (i p) fun j x => exIn (j (i q)) fun k y => isPair (k (j z)) (k x) y

private def domainF (g p q o : α) : Fml α :=
  allIn p fun i x => exIn (i p) fun j a => exIn (j (i q)) fun k b =>
    hasEdge (k (j (i g))) (k a) b ⊓ hasEdge (k (j (i o))) (k a) (k (j x))

private def imageF (g p q o : α) : Fml α :=
  allIn q fun i y => exIn (i p) fun j a => exIn (j (i q)) fun k b =>
    hasEdge (k (j (i g))) (k a) b ⊓ hasEdge (k (j (i o))) b (k (j y))

private def orderF (g p q o r : α) : Fml α :=
  allIn p fun i x => allIn (i q) fun j y => allIn (j (i p)) fun k a => allIn (k (j (i q))) fun l b =>
    ((hasEdge (l (k (j (i g)))) (l (k (j x))) (l (k y))) ⊓ hasEdge (l (k (j (i g)))) (l a) b).imp
    ((hasEdge (l (k (j (i o)))) (l (k (j x))) (l a)).iff (hasEdge (l (k (j (i r)))) (l (k y)) b))

def denseIsoF (g p q o r : α) : Fml α := rectangleF g p q ⊓ domainF g p q o ⊓ imageF g p q r ⊓ orderF g p q o r

/-- A relation that is an order isomorphism between dense suborders. -/
structure DenseGraph (w : P → ZFSet.{u}) (v : Q → ZFSet.{u}) (G : ZFSet.{u}) : Prop where
  rectangle : ∀ z ∈ G, ∃ a b, z = ZFSet.pair (w a) (v b)
  domain : ∀ p, ∃ a b, ZFSet.pair (w a) (v b) ∈ G ∧ a ≤ p
  image : ∀ q, ∃ a b, ZFSet.pair (w a) (v b) ∈ G ∧ b ≤ q
  order : ∀ a b c d, ZFSet.pair (w a) (v b) ∈ G → ZFSet.pair (w c) (v d) ∈ G → (a ≤ c ↔ b ≤ d)

theorem denseIsoF_iff (W : Transitive M) (ρ : α → M) (g p q o r : α)
    (hw : Function.Injective w) (hv : Function.Injective v)
    (hp : (ρ p).1 = ZFSet.range w) (hq : (ρ q).1 = ZFSet.range v)
    (ho : (ρ o).1 = orderCode w) (hr : (ρ r).1 = orderCode v) :
    (denseIsoF g p q o r).Realize ρ ↔ DenseGraph w v (ρ g).1 := by
  have exrange {T : Type u} (a : T → ZFSet.{u}) (f : ZFSet.{u} → Prop) :
      (∃ z, (∃ i, a i = z) ∧ f z) ↔ ∃ i, f (a i) :=
    ⟨fun ⟨_,⟨i,rfl⟩,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨_,⟨i,rfl⟩,h⟩⟩
  simp only [denseIsoF,rectangleF,domainF,imageF,orderF,realize_allIn W,realize_exIn W,Language.Formula.realize_inf,
    Language.Formula.realize_imp,Language.Formula.realize_iff,realize_hasEdge W,realize_isPair W,
    extend,Sum.elim_inl,Sum.elim_inr,hp,hq,ho,hr,ZFSet.mem_range,Set.mem_range,forall_exists_index,
    forall_apply_eq_imp_iff,exists_prop,exrange,exists_exists_and_eq_and,exists_eq_left,exists_eq_right,pair_mem_orderCode hw,pair_mem_orderCode hv,and_imp]
  exact ⟨fun h => ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩,fun h => ⟨⟨⟨h.rectangle,h.domain⟩,h.image⟩,h.order⟩⟩

theorem denseGraph_code (hw : Function.Injective w) (hv : Function.Injective v) {E : Set P} {F : Set Q} (e : E ≃o F)
    (dE : ∀ p, ∃ a ∈ E, a ≤ p) (dF : ∀ q, ∃ b ∈ F, b ≤ q) : DenseGraph w v (code w v e) := by
  have edge (p : P) (q : Q) : ZFSet.pair (w p) (v q) ∈ code w v e ↔ ∃ a : E, a.1 = p ∧ (e a).1 = q := by
    rw [code,pair_mem_graph]; simp only [hw.eq_iff,hv.eq_iff]
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz; obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hz; exact ⟨_,_,rfl⟩
  · intro p; obtain ⟨a,ha,hl⟩ := dE p
    exact ⟨a,_,(edge _ _).2 ⟨⟨a,ha⟩,rfl,rfl⟩,hl⟩
  · intro q; obtain ⟨b,hb,hl⟩ := dF q
    let i := e.symm ⟨b,hb⟩
    exact ⟨i.1,b,(edge _ _).2 ⟨i,rfl,congrArg Subtype.val (e.apply_symm_apply _)⟩,hl⟩
  · intro a b c d h h'; obtain ⟨i,rfl,rfl⟩ := (edge _ _).1 h; obtain ⟨k,rfl,rfl⟩ := (edge _ _).1 h'
    exact e.le_iff_le.symm

theorem DenseGraph.toIso {G : ZFSet.{u}} (g : DenseGraph w v G) :
    ∃ (E : Set P) (F : Set Q) (e : E ≃o F), (∀ p, ∃ a ∈ E, a ≤ p) ∧ (∀ q, ∃ b ∈ F, b ≤ q) ∧ code w v e = G := by
  let E := {p | ∃ q, ZFSet.pair (w p) (v q) ∈ G}
  let F := {q | ∃ p, ZFSet.pair (w p) (v q) ∈ G}
  let f (p : E) : F := ⟨p.2.choose,p.1,p.2.choose_spec⟩
  have edge (p : E) : ZFSet.pair (w p.1) (v (f p).1) ∈ G := p.2.choose_spec
  have order (p a : E) : f p ≤ f a ↔ p ≤ a := (g.order _ _ _ _ (edge p) (edge a)).symm
  have sur : Function.Surjective f := by
    rintro ⟨q,p,h⟩
    let a : E := ⟨p,q,h⟩
    exact ⟨a,Subtype.ext (le_antisymm ((g.order _ _ _ _ (edge a) h).1 le_rfl) ((g.order _ _ _ _ h (edge a)).1 le_rfl))⟩
  let e : E ≃o F :=
    { toEquiv := Equiv.ofBijective f ⟨(OrderEmbedding.ofMapLEIff f order).injective,sur⟩
      map_rel_iff' := order _ _ }
  refine ⟨E,F,e,fun p => ?_,fun q => ?_,?_⟩
  · obtain ⟨a,b,h,hl⟩ := g.domain p; exact ⟨a,⟨b,h⟩,hl⟩
  · obtain ⟨a,b,h,hl⟩ := g.image q; exact ⟨b,⟨a,h⟩,hl⟩
  · apply ZFSet.ext; intro z
    constructor
    · intro hz; obtain ⟨a,rfl⟩ := ZFSet.mem_range.1 hz; exact edge a
    · intro hz; obtain ⟨a,b,rfl⟩ := g.rectangle z hz
      let k : E := ⟨a,b,hz⟩
      have eq : (f k).1 = b := le_antisymm ((g.order _ _ _ _ (edge k) hz).1 le_rfl) ((g.order _ _ _ _ hz (edge k)).1 le_rfl)
      exact pair_mem_graph.2 ⟨k,rfl,congrArg v eq⟩

/-- Choose the dense isomorphism inside an elementary submodel that contains the two posets. -/
theorem reflect (m : Transitive M) (n : Transitive N) (j : M ↪ₑ[setLanguage] N) (hi : ∀ x, (j x).1 = x.1)
    (p : PosetIn M w) (q : PosetIn M v) (hw : Function.Injective w) (hv : Function.Injective v)
    {E : Set P} {F : Set Q} (e : E ≃o F) (he : code w v e ∈ N)
    (dE : ∀ p, ∃ a ∈ E, a ≤ p) (dF : ∀ q, ∃ b ∈ F, b ≤ q) :
    ∃ (D : Set P) (S : Set Q) (i : D ≃o S), (∀ p, ∃ a ∈ D, a ≤ p) ∧ (∀ q, ∃ b ∈ S, b ≤ q) ∧ code w v i ∈ M := by
  let ρ : Fin 4 → M := ![⟨_,p.carrier⟩,⟨_,q.carrier⟩,⟨_,p.order⟩,⟨_,q.order⟩]
  let φ : Fml (Fin 4) := exSets fun i g => denseIsoF g (i 0) (i 1) (i 2) (i 3)
  have h : φ.Realize (j ∘ ρ) := by
    apply (realize_exSets _ _).2
    refine ⟨⟨_,he⟩,?_⟩
    exact (denseIsoF_iff n _ _ _ _ _ _ hw hv (hi (ρ 0)) (hi (ρ 1)) (hi (ρ 2)) (hi (ρ 3))).2 (denseGraph_code hw hv e dE dF)
  obtain ⟨a,ha⟩ := (realize_exSets _ _).1 ((j.map_formula _ ρ).1 h)
  obtain ⟨D,S,i,hD,hS,eq⟩ := ((denseIsoF_iff m _ _ _ _ _ _ hw hv rfl rfl rfl rfl).1 ha).toIso
  exact ⟨D,S,i,hD,hS,eq ▸ a.2⟩

end
end Forcing.DenseIso
