import StationaryPH.Iteration.BranchLabels

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
variable {M : Set ZFSet.{u}} {I J : Type u} {α : Type}

/-- Separation of a binary relation on coded sets. -/
theorem ZFCMinus.relation_mem (W : ZFCMinus M) (w : I → ZFSet.{u}) (v : J → ZFSet.{u})
    (hI : ZFSet.range w ∈ M) (hJ : ZFSet.range v ∈ M) (r : I → J → Prop)
    (φ : Fml (Fin 2 ⊕ α)) (ρ : α → M)
    (rel : ∀ a b, φ.Realize (Sum.elim ![⟨w a,W.transitive hI (ZFSet.mem_range.2 ⟨a,rfl⟩)⟩,
      ⟨v b,W.transitive hJ (ZFSet.mem_range.2 ⟨b,rfl⟩)⟩] ρ) ↔ r a b) :
    subsetCode (prodCode w v) {p | r p.1 p.2} ∈ M := by
  let ψ : Fml (Unit ⊕ α) := exSets fun i x => exSets fun k y =>
    isPair (k (i (.inl ()))) (k x) y ⊓ φ.relabel (Sum.elim ![k x,y] (fun a => k (i (.inr a))))
  let R := subsetCode (prodCode w v) {p | r p.1 p.2}
  have prod := W.separationReplacement.prod_mem hI hJ
  have mem (a : I) (b : J) : ZFSet.pair (w a) (v b) ∈ R ↔ r a b := by
    constructor
    · intro h; obtain ⟨p,hp,he⟩ := mem_subsetCode.1 h
      obtain ⟨ha,hb⟩ := ZFSet.pair_inj.1 he
      have hh := (rel p.1 p.2).2 hp
      apply (rel a b).1
      convert hh using 1; simp only [Subtype.mk.injEq,ha,hb]
    · exact fun h => mem_subsetCode.2 ⟨(a,b),h,rfl⟩
  have t := W.toSeparation.sep_mem W.transitive ψ ρ prod (fun z => z ∈ R) (by
    rintro ⟨z,zm⟩ hz
    obtain ⟨x,hx,y,hy,he⟩ := ZFSet.mem_prod.1 hz
    change z = ZFSet.pair x y at he
    subst z
    obtain ⟨a,rfl⟩ := ZFSet.mem_range.1 hx; obtain ⟨b,rfl⟩ := ZFSet.mem_range.1 hy
    simp only [ψ,realize_exSets,Language.Formula.realize_inf,realize_isPair W.transitive,
      Language.Formula.realize_relabel,extend,Sum.elim_inl,Sum.elim_inr]
    rw [mem]
    let x : M := ⟨w a,W.transitive hI hx⟩
    let y : M := ⟨v b,W.transitive hJ hy⟩
    have eq (t u : M) : extend (extend (Sum.elim (fun _ : Unit => (⟨ZFSet.pair (w a) (v b),W.transitive prod hz⟩ : M)) ρ) t) u ∘
        Sum.elim (![Sum.inl (.inr ()),.inr ()]) (fun z => Sum.inl (Sum.inl (Sum.inr z))) = Sum.elim ![t,u] ρ := by
      funext k; cases k with | inl i => fin_cases i <;> rfl | inr k => rfl
    constructor
    · rintro ⟨t,u,hp,h⟩
      obtain ⟨h₁,h₂⟩ := ZFSet.pair_inj.1 hp; obtain rfl : t = x := Subtype.ext h₁.symm; obtain rfl : u = y := Subtype.ext h₂.symm
      exact (rel a b).1 ((eq x y) ▸ h)
    · intro h; exact ⟨x,y,rfl,(eq x y).symm ▸ (rel a b).2 h⟩)
  have ext : (ZFSet.prod (ZFSet.range w) (ZFSet.range v)).sep (· ∈ R) = R := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_sep]
    exact ⟨And.right,fun hz => ⟨by
      obtain ⟨p,_,rfl⟩ := mem_subsetCode.1 hz
      exact ZFSet.mem_prod.2 ⟨_,ZFSet.mem_range.2 ⟨p.1,rfl⟩,_,ZFSet.mem_range.2 ⟨p.2,rfl⟩,rfl⟩,hz⟩⟩
  change R ∈ M; rw [← ext]; exact t

end Forcing.SetFormula

namespace Collapse.Position
open Set Cardinal FirstOrder Extraction.InternalSets Forcing Forcing.SetFormula
universe u
noncomputable section
variable {I : Type u} [LinearOrder I] {T : Tree I} {κ : Cardinal.{u}} {M : Set ZFSet.{u}}
variable (idx : Position T ↪ κ.ord.toType) (w : Position T ↪ ZFSet.{u})

private def strictF {α : Type} (o x y : α) : Fml α := hasEdge o x y ⊓ (isEq x y).not

/-- The graph of the ordinal labels of all fibers is in the model. -/
theorem labelSet_graph_mem (W : ZFCMinus M) (nodes : ZFSet.range w ∈ M) (order : orderCode w ∈ M)
    (rank : graph w (ordinalValue ∘ idx) ∈ M) : graph w (labelSet idx) ∈ M := by
  let env : Fin 3 → M := ![⟨_,nodes⟩,⟨_,order⟩,⟨_,rank⟩]
  let φ : Fml (Fin 2 ⊕ Fin 3) :=
    (allIn (.inr 0) fun i z => (strictF (i (.inr 1)) (i (.inl 0)) z).iff (strictF (i (.inr 1)) (i (.inl 1)) z)) ⊓
    (exSets fun i ξ => exSets fun k η => isValue (k ξ) (k (i (.inr 2))) (k (i (.inl 0))) ⊓
       isValue η (k (i (.inr 2))) (k (i (.inl 1))) ⊓ isMem (k ξ) η)
  have hR := W.relation_mem w w nodes nodes (Earlier idx) φ env (by
    intro a b
    simp only [φ,strictF,Language.Formula.realize_inf,Language.Formula.realize_iff,Language.Formula.realize_not,
      realize_allIn W.transitive,realize_hasEdge W.transitive,realize_isEq,realize_exSets,realize_isValue W.transitive,
      realize_isMem,extend,Sum.elim_inl,Sum.elim_inr,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,env,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,valueAt_graph w.injective]
    change ((∀ z ∈ ZFSet.range w, (ZFSet.pair (w a) z ∈ orderCode w ∧ w a ≠ z ↔ ZFSet.pair (w b) z ∈ orderCode w ∧ w b ≠ z)) ∧
      ∃ x y : M, (x.1 = ordinalValue (idx a) ∧ y.1 = ordinalValue (idx b)) ∧ x.1 ∈ y.1) ↔ _
    have val (p : Position T) : ordinalValue (idx p) ∈ M :=
      (coordinates_mem W.transitive rank (pair_mem_graph.2 ⟨p,rfl,rfl⟩)).2
    constructor
    · rintro ⟨h,x,y,⟨hx,hy⟩,hlt⟩
      refine ⟨fun z => ?_,ordinalValue_mem.1 (hx ▸ hy ▸ hlt)⟩
      simpa only [pair_mem_orderCode w.injective,w.injective.ne_iff,lt_iff_le_and_ne] using h (w z) (ZFSet.mem_range.2 ⟨z,rfl⟩)
    · rintro ⟨hist,hlt⟩
      refine ⟨?_,⟨_,val a⟩,⟨_,val b⟩,⟨rfl,rfl⟩,ordinalValue_mem.2 hlt⟩
      intro z hz; obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hz
      simpa only [pair_mem_orderCode w.injective,w.injective.ne_iff,← lt_iff_le_and_ne] using hist i)
  exact W.collapse_graph_mem w nodes (earlier_wf idx) ⟨_,hR⟩ (fun a b => val_mem_subsetCode (prodCode_injective w.injective w.injective) (a := (a,b)))

end
end Collapse.Position
