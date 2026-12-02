import StationaryPH.Iteration.NamedFirstLift

namespace Forcing.GenericFilterName
open Set FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {P Q S : Type u} [Preorder P] [Preorder Q] [OrderTop Q] [Preorder S] [OrderTop S]
variable {M : Set ZFSet.{u}} {v : Q → ZFSet.{u}} (K : GenericFilterName M v S)

def filterName : Name S := SubsetName.toName {i : Q × S | K.mem i.2 i.1} v

omit [OrderTop Q] in
theorem mem_filterName (hv : Function.Injective v) (q : Q) (s : S) :
    (check (v q)).ForcesMem K.filterName s ↔ ∀ t ≤ s, ∃ u ≤ t, K.mem u q := by
  rw [filterName,← SubsetName.forces_iff_mem _ hv]
  exact ⟨fun h t ht => by obtain ⟨u,hu,z,hz,hm⟩ := h t ht; exact ⟨u,hu,K.mono hz hm⟩,
    fun h t ht => by obtain ⟨u,hu,hm⟩ := h t ht; exact ⟨u,hu,u,le_rfl,hm⟩⟩

theorem eval_generic (m : PosetIn M v) (s : S) : (K.eval (genericTags.toName v)).ForcesEq K.filterName s := by
  constructor
  · rintro ⟨⟨⟨q,r⟩,hqr⟩,z,hz⟩ t _ ht
    change q = r at hqr; subst r
    exact ⟨t,le_rfl,⟨(q,z),hz⟩,ht,K.eval_check m (v q) t⟩
  · rintro ⟨⟨q,z⟩,hz⟩ t _ ht
    exact ⟨t,le_rfl,⟨⟨(q,q),rfl⟩,z,hz⟩,ht,K.eval_check m (v q) t⟩

theorem filterName_in_model [Small.{u} M] (W : ZFCMinus M) (m : PosetIn M v) (hv : Function.Injective v) (s : S) :
    K.filterName.ForcesMem K.model s :=
  Name.forcesMem_congr (K.eval_generic m s) (Name.forcesEq_refl _ _) (K.mem_model W m hv ⟨_,W.genericCode_mem v (m.conditions ⊤) m.carrier⟩ s)

omit [Preorder P] [OrderTop Q] in
theorem eval_check_of_ground (i : P → Q) (G : Set P) (ground : ∀ s p, K.mem s (i p) → p ∈ G)
    (dense : ∀ p ∈ G, ∀ s, ∃ t ≤ s, K.mem t (i p)) (τ : Name P) (s : S) :
    (K.eval (τ.mapCondition i)).ForcesEq (check (τ.val G)) s := by
  induction τ generalizing s with | mk I τ c ih =>
    rw [check_eq]
    constructor
    · rintro ⟨j,z,hz⟩ t _ _
      have mem : (τ j).val G ∈ (Name.mk I τ c).val G := (Name.mem_val_iff_tag _ _ _).2 ⟨j,ground z (c j) hz,rfl⟩
      let a : ((Name.mk I τ c).val G).toSet := ⟨_,mem⟩
      refine ⟨t,le_rfl,equivShrink _ a,le_top,?_⟩
      simpa only [Equiv.symm_apply_apply] using ih j t
    · intro j t _ _
      let a := (equivShrink ((Name.mk I τ c).val G).toSet).symm j
      obtain ⟨k,hk,he⟩ := (Name.mem_val_iff_tag _ _ _).1 a.2
      obtain ⟨u,hu,hm⟩ := dense (c k) hk t
      refine ⟨u,hu,⟨k,u,hm⟩,le_rfl,?_⟩
      change (K.eval ((τ k).mapCondition i)).ForcesEq (check a.val) u
      change (τ k).val G = a.val at he
      rw [← he]; exact ih k u

end
end Forcing.GenericFilterName

namespace Levy.Embedding
open Set Cardinal FirstOrder Extraction.InternalSets Forcing Forcing.SetFormula
universe u
noncomputable section
variable {ν κ : Cardinal.{u}} {M N : Set ZFSet.{u}} [Small.{u} N] (E : Embedding ν κ M N)
variable {S : Type u} [Preorder S] [OrderTop S] {G : Set E.cut.P.Condition}

/-- Every set in N[G] is forced to be in N[K], with its check name. -/
theorem check_mem_namedProduct (gM : GenericOver M E.cut.P.code G) (gN : GenericOver N E.cut.P.code G)
    (H : GenericFilterName (extension N E.cut.P.code G) E.cut.Q.code S) {a : ZFSet.{u}} (ha : a ∈ extension N E.cut.P.code G) (s : S) :
    let L := E.booleanLift gM gN
    let J := L.toPartialProduct.namedProduct H
    (check a).ForcesMem J.model s := by
  intro L J
  obtain ⟨τ,hτ,rfl⟩ := ha
  have axEq : E.cut.R.code ∘ L.axis = E.cut.P.code := by
    funext p; change E.cut.R.code (E.cut.join (p,⊤)) = _
    rw [E.cut.code_join,E.cut.Q.code_top]; apply ZFSet.ext; intro z; simp [ZFSet.mem_union]
  let τ' := τ.mapCondition L.axis
  have code : τ'.code E.cut.R.code ∈ N := by rw [Name.code_mapCondition,axEq]; exact hτ
  have pos := E.targetQ.of_subset (ground_subset_extension E.target (E.targetP.conditions ⊤) (gN.top_mem E.targetP))
  have axis (p : E.cut.P.Condition) (t : S) : J.mem t (L.axis p) ↔ p ∈ G ∧ H.mem t ⊤ := by
    change (L.π (L.π.symm (p,⊤))).1 ∈ G ∧ H.mem t (L.π (L.π.symm (p,⊤))).2 ↔ _
    rw [L.π.apply_symm_apply]
  have eq := J.eval_check_of_ground L.axis G (fun t p h => ((axis p t).1 h).1) (fun p hp t => by
    obtain ⟨u,hu,hm⟩ := H.dense_top pos t; exact ⟨u,hu,(axis p u).2 ⟨hp,hm⟩⟩) τ s
  exact Name.forcesMem_congr eq (Name.forcesEq_refl _ _) (J.mem_model E.target E.targetR E.cut.R.code_injective ⟨τ',code⟩ s)

end
end Levy.Embedding
