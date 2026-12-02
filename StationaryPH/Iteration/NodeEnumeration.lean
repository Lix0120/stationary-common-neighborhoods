import StationaryPH.Iteration.MaterialNodes

namespace Forcing.SetFormula
open Set Cardinal FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {I : Type u} {κ : Cardinal.{u}}

/-- An internal κ-indexing of the members of a hereditarily κ-sized set. -/
theorem rank_graph_of_hereditary (W : ZFCMinus M) (x : I ↪ ZFSet.{u}) (H : ZFSet.range x ∈ hereditarySets M κ.ord.toType) :
    ∃ idx : I ↪ κ.ord.toType, graph x (ordinalValue ∘ idx) ∈ M := by
  let U := ZFSet.range x
  let F := Enumeration.elements W H
  let b (i : I) := (equivShrink U.toSet) ⟨x i,ZFSet.mem_range.2 ⟨i,rfl⟩⟩
  have hb (i) : groundElement U (b i) = x i := congrArg Subtype.val ((equivShrink U.toSet).symm_apply_apply _)
  have inj : Function.Injective b := fun i k h => x.injective ((hb i).symm.trans ((congrArg (groundElement U) h).trans (hb k)))
  have sur : Function.Surjective b := by
    intro k
    obtain ⟨i,hi⟩ := ZFSet.mem_range.1 ((equivShrink U.toSet).symm k).2
    exact ⟨i,(equivShrink U.toSet).symm.injective (Subtype.ext ((hb i).trans hi))⟩
  let idx := (⟨b,inj⟩ : I ↪ _).trans F.index
  refine ⟨idx,?_⟩
  let g (k) := ZFSet.pair (ordinalValue (F.index k)) (groundElement U k)
  have h := W.termImage_mem (show ZFSet.range g ∈ M from F.graph_mem) (Term.pair (.second .input) (.first .input))
  have eq : ZFSet.range (fun k => ZFSet.pair (secondCoord (g k)) (firstCoord (g k))) = graph x (ordinalValue ∘ idx) := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_range,graph,ZFSet.mem_range]
    constructor
    · rintro ⟨k,h⟩; obtain ⟨i,rfl⟩ := sur k; exact ⟨i,by simpa only [g,firstCoord_pair,secondCoord_pair,hb] using h⟩
    · rintro ⟨i,rfl⟩; exact ⟨b i,by simp only [g,firstCoord_pair,secondCoord_pair,hb]; rfl⟩
  exact eq ▸ h

end
end Forcing.SetFormula

namespace Collapse
open Set Cardinal FirstOrder Threading Threading.Material Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {μ κ : Cardinal.{u}} {A : Type u} [AddCommGroup A] (c : A ↪ ZFSet.{u})
variable {M : Set ZFSet.{u}} (hm : μ.IsRegular) (hr : κ.IsRegular) (le : μ ≤ κ)

theorem node_order_mem (W : ZFCMinus M) (nodes : ZFSet.range (nodeCode c hm hr le) ∈ M)
    (order : orderCode (prodCode (pairedCode (K := κ.ord.toType) c) (Levy.Embedding.coordinateCode (ν := μ) (κ := κ))) ∈ M) :
    orderCode (nodeCode c hm hr le) ∈ M := by
  let w := nodeCode c hm hr le
  let φ : Fml (Fin 2 ⊕ Unit) := hasEdge (.inr ()) (.inl 0) (.inl 1)
  apply W.relation_mem w w nodes nodes (· ≤ ·) φ (fun _ => ⟨_,order⟩)
  intro a b
  rw [realize_hasEdge W.transitive]
  let f := toProduct (A := A) hm hr le
  let C := Levy.Embedding.coordinateCode (ν := μ) (κ := κ)
  have emb : Function.Injective C := by
    intro a b h; change Levy.Embedding.coordinateCode a = Levy.Embedding.coordinateCode b at h
    exact le_antisymm ((Levy.Embedding.coordinateCode_subset _ _).1 (h ▸ fun _ h => h))
      ((Levy.Embedding.coordinateCode_subset _ _).1 (h.symm ▸ fun _ h => h))
  exact (pair_mem_orderCode (prodCode_injective (pairedCode_injective c) emb) (f a) (f b)).trans f.le_iff_le

theorem node_level_mem (W : ZFCMinus M) (nodes : ZFSet.range (nodeCode c hm hr le) ∈ M)
    (hμ : Levy.ordinalSet μ ∈ M) (hκ : Levy.ordinalSet κ ∈ M) :
    graph (nodeCode c hm hr le) (ordinalValue ∘ Position.level) ∈ M := by
  let w := nodeCode c hm hr le
  let ρ : Bool → M := Bool.rec ⟨_,hμ⟩ ⟨_,hκ⟩
  let φ : Fml (Fin 2 ⊕ Bool) := exSets fun i d => exSets fun j q =>
    isPair (j (i (.inl 0))) (j d) q ⊓ levelF q (j (i (.inr true))) (j (i (.inr false))) (j (i (.inl 1)))
  have R := W.relation_mem w ordinalValue nodes hμ (fun p a => p.level = a) φ ρ (by
    intro p a
    let f := toProduct (A := A) hm hr le p
    let d : M := ⟨pairedCode c f.1,(coordinates_mem W.transitive nodes (show ZFSet.pair (pairedCode c f.1) (Levy.Embedding.coordinateCode f.2) ∈ ZFSet.range w from ZFSet.mem_range.2 ⟨p,rfl⟩)).1⟩
    let q : M := ⟨Levy.Embedding.coordinateCode f.2,(coordinates_mem W.transitive nodes (show ZFSet.pair (pairedCode c f.1) (Levy.Embedding.coordinateCode f.2) ∈ ZFSet.range w from ZFSet.mem_range.2 ⟨p,rfl⟩)).2⟩
    simp only [φ,realize_exSets,Language.Formula.realize_inf,realize_isPair W.transitive]
    constructor
    · rintro ⟨d',q',he,h⟩
      change ZFSet.pair d.1 q.1 = ZFSet.pair d'.1 q'.1 at he
      obtain ⟨dx,qx⟩ := ZFSet.pair_inj.1 he
      obtain rfl : d' = d := Subtype.ext dx.symm; obtain rfl : q' = q := Subtype.ext qx.symm
      exact Iic_injective ((levelF_iff W _ _ _ _ _ f.2 a rfl rfl rfl rfl).1 h)
    · rintro rfl; exact ⟨d,q,rfl,(levelF_iff W _ _ _ _ _ f.2 p.level rfl rfl rfl rfl).2 rfl⟩)
  have eq : subsetCode (prodCode w ordinalValue) {p | p.1.level = p.2} = graph w (ordinalValue ∘ Position.level) := by
    apply ZFSet.ext; intro z; rw [mem_subsetCode,graph,ZFSet.mem_range]
    exact ⟨fun ⟨⟨p,a⟩,h,he⟩ => by change p.level = a at h; subst a; exact ⟨p,he⟩,fun ⟨p,he⟩ => ⟨(p,p.level),rfl,he⟩⟩
  exact eq ▸ R

end
end Collapse
