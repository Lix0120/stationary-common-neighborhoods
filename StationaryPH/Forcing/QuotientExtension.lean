import StationaryPH.Forcing.ForcedQuotient
import StationaryPH.Threading.Names.Model

namespace Forcing.ForcingProjection
open Set Cardinal FirstOrder SetFormula Threading Extraction.InternalSets
universe u
noncomputable section
variable {P Q I : Type u} [Preorder P] [OrderTop P] [Preorder Q] {κ : Cardinal.{u}}
variable {M : Set ZFSet.{u}} {w : P → ZFSet.{u}} {v : Q → ZFSet.{u}}
variable (m : PosetIn M w) (W : ZFCMinus M)

def internalGround : Checked.Ground (internalNames M w) M :=
  ⟨W.transitive,fun _ hz => W.checkCode_mem w (m.conditions ⊤) hz⟩

variable (π : ForcingProjection Q P)

def quotientNamesIn (q : PosetIn M v) (hv : Function.Injective v) (i : I → ZFSet.{u}) (ind : ZFSet.range i ∈ M)
    (proj : graph v (w ∘ π.map) ∈ M) : π.QuotientNames (internalGround m W) I where
  idx j := ⟨i j,W.transitive ind (ZFSet.mem_range.2 ⟨j,rfl⟩)⟩
  obj x := ⟨v x,q.conditions x⟩
  idxSet := m.checkInternal W ⟨_,ind⟩
  objSet := m.checkInternal W ⟨_,q.carrier⟩
  idx_eq := rfl
  obj_eq := rfl
  order := ⟨orderCode v,q.order⟩
  edge := fun x y => pair_mem_orderCode hv x y
  quotient := ⟨_,by
    apply code_of_tagRelation W w (m.conditions ⊤) v π.quotientTags
    have eq : tagRelation w v π.quotientTags = graph v (w ∘ π.map) := by
      ext z; rw [tagRelation,mem_subsetCode,graph,ZFSet.mem_range]
      constructor
      · rintro ⟨⟨x,p⟩,e,rfl⟩
        exact ⟨x,congrArg (ZFSet.pair _) (congrArg w (show p=π.map x from e).symm)⟩
      · rintro ⟨x,rfl⟩
        exact ⟨(x,π.map x),rfl,rfl⟩
    exact eq.symm ▸ proj⟩
  quotient_eq := rfl
  obj_inj := hv

namespace QuotientNames
variable {U : Set ZFSet.{u}} (tr : Transitive U)
include tr in
private theorem realize_edge {α : Type} (d i x : α) (ρ : α → U) :
    (edgeF d i x).Realize ρ ↔ ZFSet.pair (ρ i).1 (ρ x).1 ∈ (ρ d).1 := by rw [edgeF,Language.Formula.realize_relabel,realize_hasEdge tr]; rfl

variable (ρ : Fin 5 → U) (i : I → ZFSet.{u}) (v : Q → ZFSet.{u}) (S : Set Q) (D : I → Q → Prop)
variable (hI : (ρ 0).1 = ZFSet.range i) (hQ : (ρ 1).1 = ZFSet.range v)
    (hL : ∀ x y, ZFSet.pair (v x) (v y) ∈ (ρ 2).1 ↔ x ≤ y)
    (hS : ∀ x, v x ∈ (ρ 3).1 ↔ x ∈ S) (hD : ∀ j x, ZFSet.pair (i j) (v x) ∈ (ρ 4).1 ↔ D j x)
include tr hI hQ hL hS hD

theorem lower_realize : lowerF.Realize ρ ↔ ∀ j x y, x ∈ S → x ≤ y → D j y → D j x := by
  simp only [lowerF,realize_allIn tr,Language.Formula.realize_imp,Language.Formula.realize_inf,realize_isMem,realize_edge tr,
    extend,Sum.elim_inl,Sum.elim_inr,hI,hQ,ZFSet.mem_range,Set.mem_range,forall_exists_index,forall_apply_eq_imp_iff,hS,hL,hD,and_imp]

theorem dense_realize : denseF.Realize ρ ↔ ∀ j x, x ∈ S → ∃ y ∈ S, y ≤ x ∧ D j y := by
  simp only [denseF,realize_allIn tr,realize_exIn tr,Language.Formula.realize_imp,Language.Formula.realize_inf,realize_isMem,realize_edge tr,
    extend,Sum.elim_inl,Sum.elim_inr,hI,hQ,ZFSet.mem_range,Set.mem_range,forall_exists_index,forall_apply_eq_imp_iff,hS,hL,hD,exists_prop,
    exists_exists_eq_and,and_assoc,exists_and_left]

theorem intersection_realize : intersectionF.Realize ρ ↔ ∀ x ∈ S, ∃ y ∈ S, y ≤ x ∧ ∀ j, D j y := by
  simp only [intersectionF,realize_allIn tr,realize_exIn tr,Language.Formula.realize_imp,Language.Formula.realize_inf,realize_isMem,realize_edge tr,
    extend,Sum.elim_inl,Sum.elim_inr,hI,hQ,ZFSet.mem_range,Set.mem_range,forall_exists_index,forall_apply_eq_imp_iff,hS,hL,hD,exists_prop,
    exists_exists_eq_and,and_assoc,exists_and_left]

end QuotientNames

include m W in
/-- In M[G] every <κ sequence in M[G] of dense open subsets of the quotient has dense intersection. -/
theorem extension_intersection (dis : Descent.Distributive κ Q) (small : #I < κ)
    (q : PosetIn M v) (hv : Function.Injective v) (hw : Function.Injective w)
    (i : I → ZFSet.{u}) (ind : ZFSet.range i ∈ M) (proj : graph v (w ∘ π.map) ∈ M)
    {G : Set P} (gen : GenericOver M w G) (a : extension M w G)
    (D : I → Q → Prop) (hD : ∀ j x, ZFSet.pair (i j) (v x) ∈ a.1 ↔ D j x)
    (lower : ∀ j x y, π.map x ∈ G → x ≤ y → D j y → D j x)
    (dense : ∀ j x, π.map x ∈ G → ∃ y, π.map y ∈ G ∧ y ≤ x ∧ D j y) :
    ∀ x, π.map x ∈ G → ∃ y, π.map y ∈ G ∧ y ≤ x ∧ ∀ j, D j y := by
  let C := quotientNamesIn m W π q hv i ind proj
  let an := nameOfValue a
  let env := C.env an
  let ρ (j : Fin 5) : extension M w G := ⟨(env j).1.val G,(env j).1,(env j).2,rfl⟩
  let S := π.map ⁻¹' G
  have ht := gen.top_mem m
  have hi : (ρ 0).1 = ZFSet.range i := val_check ht (ZFSet.range i)
  have hq : (ρ 1).1 = ZFSet.range v := val_check ht (ZFSet.range v)
  have eo : (ρ 2).1 = orderCode v := val_check ht (orderCode v)
  have ho (x y : Q) : ZFSet.pair (v x) (v y) ∈ (ρ 2).1 ↔ x ≤ y := eo ▸ pair_mem_orderCode hv x y
  have hs (x : Q) : v x ∈ (ρ 3).1 ↔ x ∈ S :=
    (π.quotientTags.mem_val ht hv x).trans (π.eval_quotient x)
  have ed : (ρ 4).1 = a.1 := val_nameOfValue a
  have hd (j x) : ZFSet.pair (i j) (v x) ∈ (ρ 4).1 ↔ D j x := ed ▸ hD j x
  have tr : Transitive (extension M w G) := fun e => extension_transitive M w G W.transitive e
  have rule := (m.truth_extension W hw gen _ ρ env (fun _ => rfl)).2
    ⟨⊤,ht,C.forces_intersection dis small an ⊤⟩
  have l := (QuotientNames.lower_realize tr ρ i v S D hi hq ho hs hd).2 lower
  have d := (QuotientNames.dense_realize tr ρ i v S D hi hq ho hs hd).2 dense
  exact (QuotientNames.intersection_realize tr ρ i v S D hi hq ho hs hd).1
    ((Language.Formula.realize_imp.1 rule) (Language.Formula.realize_inf.2 ⟨l,d⟩))

end
end Forcing.ForcingProjection
