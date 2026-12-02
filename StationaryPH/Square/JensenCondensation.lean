import StationaryPH.Square.JensenDefinition
import StationaryPH.Square.JensenHeight

namespace Square.Jensen
open Set Forcing Forcing.SetFormula FirstOrder
open Constructible (ordinal)
open scoped Ordinal
universe u
noncomputable section

private theorem Rud.nonzero {n : ℕ} (g : Rud n) : Nonempty (Fin n) := by
  induction g with
  | proj i | diff i _ | pair i _ => exact ⟨i⟩
  | comp _ _ h ih => exact ih h.some
  | union _ _ => exact ⟨0⟩

/-- Every J-level is closed under the rudimentary functions. -/
theorem level_closed (α : Ordinal.{u}) : Closed (level α).toSet := by
  intro n g v hv
  choose β hβ h using fun i => mem_level.1 (hv i)
  let m := Finset.univ.sup β
  have hm : m < α := (Finset.sup_lt_iff (bot_le.trans_lt (hβ g.nonzero.some))).2 (fun i _ => hβ i)
  have hv' (i) : v i ∈ rud (level m) := by
    rw [← level_succ]
    apply level_mono (Order.succ_le_succ (Finset.le_sup (f := β) (Finset.mem_univ i)))
    simpa only [level_succ] using h i
  exact mem_level.2 ⟨m,hm,closure_closed _ g v hv'⟩

theorem level_mem_level {β α : Ordinal.{u}} (h : β < α) : level β ∈ level α :=
  mem_level.2 ⟨β,h,subset_closure _ (ZFSet.mem_insert_iff.2 (Or.inl rfl))⟩

private theorem index_mem {β α : Ordinal.{u}} (h : β < α) : ordinal β ∈ level α := by
  apply (ordinal_mem_level α β).2
  apply h.trans_le
  simpa only [one_mul] using mul_le_mul_right' (show (1 : Ordinal.{u}) ≤ ω from
    (by simpa using (Ordinal.nat_lt_omega0 1).le)) α

/-- The graph of ⟨Jᵦ | β < α⟩ is in J_(α+1). -/
theorem levelGraph_mem (α : Ordinal.{u}) : levelGraph α ∈ level (Order.succ α) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    let W := (level α).toSet
    have tr : Transitive W := fun {_ _} h h' => level_transitive α _ h h'
    have closed : Closed W := level_closed α
    let φ : Fml (Unit ⊕ Empty) := exSets fun l i => exSets fun m y =>
      ordinalF (m i) ⊓ (isPair (m (l (Sum.inl ()))) (m i) y ⊓ levelF.{u} (m i) y)
    rw [level_succ]
    apply Def_subset_rud
    apply Constructible.definable_subset _ φ Empty.elim
    · intro z
      simp only [φ,realize_exSets,Language.Formula.realize_inf,realize_ordinalF tr,realize_isPair tr,
        extend,Sum.elim_inl,Sum.elim_inr,levelGraph,ZFSet.mem_range]
      constructor
      · rintro ⟨β,h⟩
        have hg := level_mono (Order.succ_le_iff.2 β.2) (ih β.1 β.2)
        exact ⟨⟨ordinal β.1,index_mem β.2⟩,⟨level β.1,level_mem_level β.2⟩,Constructible.ordinal_isOrdinal _,
          h.symm,realize_levelF_of_graph tr closed _ rfl hg rfl⟩
      · rintro ⟨i,y,hi,he,hy⟩
        have hi' := (Constructible.ordinal_rank_eq hi).symm
        have h := eq_level_of_realize tr closed _ hi' hy
        have lt : i.1.rank < α := by
          by_contra! hn
          have hyJ : y.1 ∈ level i.1.rank := level_mono hn y.2
          exact ZFSet.mem_irrefl _ (h ▸ hyJ)
        refine ⟨⟨i.1.rank,lt⟩,?_⟩
        change ZFSet.pair (ordinal i.1.rank) (level i.1.rank) = z.1
        exact (congrArg₂ ZFSet.pair hi'.symm h.symm).trans he.symm
    · intro z hz
      obtain ⟨β,rfl⟩ := ZFSet.mem_range.1 hz
      exact closed.pairCode (index_mem β.2) (level_mem_level β.2)

private def basisSentence (k : Basis) : setLanguage.Sentence :=
  allSets fun _ a => allSets fun i b => allSets fun j c => exSets fun l y => Basis.evalF.{u} k y (l (j (i a))) (l (j b)) (l c)

private theorem realize_basisSentence {W : Set ZFSet.{u}} (hW : Transitive W) (k : Basis) :
    W ⊨ basisSentence.{u} k ↔ ∀ a b c : W, k.eval a.1 b.1 c.1 ∈ W := by
  simp only [basisSentence,Language.Sentence.Realize,realize_allSets,realize_exSets,Basis.realize_evalF hW,
    extend,Sum.elim_inl,Sum.elim_inr]
  exact forall_congr' fun a => forall_congr' fun b => forall_congr' fun c =>
    ⟨fun ⟨y,hy⟩ => hy ▸ y.2,fun h => ⟨⟨_,h⟩,rfl⟩⟩

private def levelSentence : setLanguage.Sentence := allSets fun _ x => exSets fun i a => exSets fun j y =>
  ordinalF (j a) ⊓ (levelF.{u} (j a) y ⊓ memRudF.{u} (j (i x)) y)

private theorem models_levelSentence (α : Ordinal.{u}) : (level α).toSet ⊨ levelSentence.{u} := by
  have ht : Transitive (level α).toSet := fun {_ _} h hx => level_transitive α _ h hx
  simp only [levelSentence,Language.Sentence.Realize,realize_allSets,realize_exSets,
    Language.Formula.realize_inf,realize_ordinalF ht,realize_memRudF ht (level_closed α),
    extend,Sum.elim_inl,Sum.elim_inr]
  intro x
  obtain ⟨β,hβ,hx⟩ := mem_level.1 x.2
  exact ⟨⟨ordinal β,index_mem hβ⟩,⟨level β,level_mem_level hβ⟩,Constructible.ordinal_isOrdinal _,
    realize_levelF_of_graph ht (level_closed α) _ rfl (level_mono (Order.succ_le_iff.2 hβ) (levelGraph_mem β)) rfl,hx⟩

/-- A transitive set elementarily equivalent to a J-level is a J-level. -/
theorem exists_level_of_elementarilyEquivalent {t : ZFSet.{u}} (ht : t.IsTransitive) {α : Ordinal.{u}}
    (equiv : (level α).toSet ≅[setLanguage] t.toSet) : ∃ β : Ordinal.{u}, t = level β := by
  have tr : Transitive t.toSet := fun {_ _} h hx => ht _ h hx
  by_cases hne : t.toSet.Nonempty
  · have hclosed : Closed t.toSet := by
      apply (Basis.closed_iff hne).2
      intro k a b c ha hb hc
      have htα : Transitive (level α).toSet := fun {_ _} h hx => level_transitive α _ h hx
      have hs := (Language.elementarilyEquivalent_iff.1 equiv (basisSentence.{u} k)).1
        ((realize_basisSentence htα k).2 (fun a b c => Basis.of_closed (level_closed α) k a.2 b.2 c.2))
      exact (realize_basisSentence tr k).1 hs ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
    have H := (Language.elementarilyEquivalent_iff.1 equiv levelSentence.{u}).1 (models_levelSentence α)
    simp only [levelSentence,Language.Sentence.Realize,realize_allSets,realize_exSets,
      Language.Formula.realize_inf,realize_ordinalF tr,realize_memRudF tr hclosed,
      extend,Sum.elim_inl,Sum.elim_inr] at H
    have cov (x : t.toSet) : ∃ β : Ordinal.{u}, level β ∈ t ∧ x.1 ∈ rud (level β) := by
      obtain ⟨a,y,ha,hy,hx⟩ := H x
      have eq := eq_level_of_realize tr hclosed _ (Constructible.ordinal_rank_eq ha).symm hy
      exact ⟨a.1.rank,eq ▸ y.2,eq ▸ hx⟩
    choose β hβ hx using cov
    let γ := ⨆ x : t.toSet, Order.succ (β x)
    refine ⟨γ,ZFSet.ext fun z => ⟨fun hz => mem_level.2 ⟨β ⟨z,hz⟩,
      (Order.lt_succ _).trans_le (Ordinal.le_iSup (fun x : t.toSet => Order.succ (β x)) ⟨z,hz⟩),hx _⟩,?_⟩⟩
    intro hz
    obtain ⟨δ,hδ,hd⟩ := mem_level.1 hz
    obtain ⟨x,hx⟩ := Ordinal.lt_iSup_iff.1 hδ
    have hr : z ∈ rud (level (β x)) := by
      rw [← level_succ]
      exact level_mono (Order.succ_le_iff.2 hx) (level_succ δ ▸ hd)
    exact closure_least hclosed (a := Insert.insert (level (β x)) (level (β x))) (fun y hy =>
      (ZFSet.mem_insert_iff.1 hy).elim (fun e => e ▸ hβ x) (tr (hβ x))) hr
  · exact ⟨0,by rw [level_zero]; apply ZFSet.ext; intro x; exact ⟨fun h => (hne ⟨x,h⟩).elim,fun h => (ZFSet.not_mem_empty x h).elim⟩⟩

end
end Square.Jensen
