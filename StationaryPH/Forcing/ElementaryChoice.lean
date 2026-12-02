import StationaryPH.Forcing.ElementaryModel

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {M N : Set ZFSet.{u}} {α : Type}

def transitiveF (x : α) : Fml α := allIn x fun i y => isSubset y (i x)
def ordinalF (x : α) : Fml α := transitiveF x ⊓ allIn x fun _ y => transitiveF y

theorem realize_transitiveF (hM : Transitive M) (ρ : α → M) (x : α) :
    (transitiveF x).Realize ρ ↔ (ρ x).1.IsTransitive := by
  simp only [transitiveF,realize_allIn hM,realize_isSubset hM,extend,Sum.elim_inl,Sum.elim_inr]; rfl

theorem realize_ordinalF (hM : Transitive M) (ρ : α → M) (x : α) :
    (ordinalF x).Realize ρ ↔ (ρ x).1.IsOrdinal := by
  simp only [ordinalF,Language.Formula.realize_inf,realize_transitiveF hM,realize_allIn hM,
    extend,Sum.elim_inl,Sum.elim_inr,ZFSet.isOrdinal_iff_forall_mem_isTransitive]

def functionalF (g : α) : Fml α :=
  allSets fun i a => allSets fun k x => allSets fun l y =>
    (hasEdge (l (k (i g))) (l (k a)) (l x)).imp ((hasEdge (l (k (i g))) (l (k a)) y).imp (isEq (l x) y))

theorem realize_functionalF (hM : Transitive M) (ρ : α → M) (g : α) :
    (functionalF g).Realize ρ ↔ ∀ a x y : ZFSet.{u}, ZFSet.pair a x ∈ (ρ g).1 → ZFSet.pair a y ∈ (ρ g).1 → x = y := by
  simp only [functionalF,realize_allSets,Language.Formula.realize_imp,realize_hasEdge hM,realize_isEq,extend,
    Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun H a x y hx hy => H ⟨a,(coordinates_mem hM (ρ g).2 hx).1⟩ ⟨x,(coordinates_mem hM (ρ g).2 hx).2⟩
    ⟨y,(coordinates_mem hM (ρ g).2 hy).2⟩ hx hy,fun H a x y => H a.1 x.1 y.1⟩

private def choiceF (a : α) : Fml α :=
  exSets fun i o => exSets fun k g => ordinalF (k o) ⊓ functionalF g ⊓
    allIn (k (i a)) fun l x => exIn (l (k o)) fun m t => hasEdge (m (l g)) t (m x)

private theorem realize_choiceF (ht : Transitive M) (ρ : α → M) (a : α) : (choiceF a).Realize ρ ↔
    ∃ o g : M, (o.1.IsOrdinal ∧ (∀ i x y, ZFSet.pair i x ∈ g.1 → ZFSet.pair i y ∈ g.1 → x = y)) ∧
      ∀ x ∈ (ρ a).1, ∃ i ∈ o.1, ZFSet.pair i x ∈ g.1 := by
  simp only [choiceF,realize_exSets,Language.Formula.realize_inf,realize_ordinalF ht,realize_functionalF ht,
    realize_allIn ht,realize_exIn ht,realize_hasEdge ht,extend,Sum.elim_inl,Sum.elim_inr,exists_prop]

/-- A transitive elementary extension containing ω satisfies ZFC⁻ with Collection. -/
theorem ZFCMinus.ofElementary (modM : ZFCMinus M) (j : M ↪ₑ[setLanguage] N) (tn : Transitive N) (hω : ZFSet.omega ∈ N) :
    ZFCMinus N := by
  let zf := modM.toZFMinus.ofElementary j tn hω
  refine ⟨zf,fun a => ?_⟩
  have H := valid_of_elementary j ⟨_,modM.empty_mem⟩ (choiceF (() : Unit)) (by
    intro ρ
    obtain ⟨o,ho,e,he⟩ := modM.wellOrder (ρ ())
    apply (realize_choiceF modM.transitive _ _).2
    refine ⟨o,⟨_,he⟩,⟨ho,?_⟩,?_⟩
    · intro i x y hx hy
      obtain ⟨k,hk,rfl⟩ := pair_mem_graph.1 hx
      obtain ⟨l,hl,rfl⟩ := pair_mem_graph.1 hy
      exact congrArg (fun t => (e t).1) (Subtype.ext (hk.trans hl.symm))
    · intro x hx
      let i := e.symm ⟨x,hx⟩
      exact ⟨i.1,i.2,pair_mem_graph.2 ⟨i,rfl,congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩⟩) (fun _ => a)
  obtain ⟨o,g,⟨ho,hf⟩,hc⟩ := (realize_choiceF tn (fun _ => a) ()).1 H
  exact zf.wellOrder_of_cover a o g ho hf hc

end
end Forcing.SetFormula
