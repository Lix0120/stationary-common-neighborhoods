import StationaryPH.Square.StrongAdmissibility

namespace Square.Jensen
open Set Function
universe u
noncomputable section

namespace SigmaDef
variable {ι : Type}

theorem before (i j : ι) : SigmaDef (fun _ _ v => CanonicalOrder.before (v i).1 (v j).1 : Pred.{u} ι) := by
  let f : Fin 3 → Option (Option ι) := ![none,some (some j),some none]
  let h := (ofDelta.{u} (.pure (CanonicalOrder.matrix.{u}.map f))).ex
  apply ((h.conj (ofDelta.{u} (.pure (.mem (some i) none)))).ex).congr
  intro α A v
  have eval (p d : (level α).toSet) : (CanonicalOrder.matrix.{u}.map f).eval
      (fun k : Option (Option ι) => (k.elim d (fun j => j.elim p v)).1) ↔
      CanonicalOrder.matrix.{u}.eval ![d.1,(v j).1,p.1] := by
    rw [Delta.eval_map]
    have e : (fun k : Option (Option ι) => (k.elim d (fun j => j.elim p v)).1) ∘ f = ![d.1,(v j).1,p.1] := by
      funext z; fin_cases z <;> rfl
    rw [e]
  constructor
  · rintro ⟨p,⟨d,hd⟩,hp⟩
    have pred := (CanonicalOrder.predecessors_iff (v j).2).1 ⟨d.1,d.2,(eval p d).1 hd⟩
    exact (pred (v i).1).1 hp
  · intro be
    obtain ⟨p,hp,pred⟩ := CanonicalOrder.predecessors_mem (v j).2
    obtain ⟨d,hd,mat⟩ := (CanonicalOrder.predecessors_iff (v j).2).2 pred
    exact ⟨⟨p,hp⟩,⟨⟨d,hd⟩,(eval _ _).2 mat⟩,(pred _).2 be⟩

end SigmaDef

namespace Skolem

/-- The inverse collapse of a pure Σ₁ substructure of Jα. -/
structure CollapseMap (X : Set ZFSet.{u}) (α β : Ordinal.{u}) where
  toFun : (level β).toSet → (level α).toSet
  range_eq : Set.range (fun x => (toFun x).1) = X
  collapse_eq (x : (level β).toSet) : Hull.collapse X (toFun x).1 = x.1
  elementary {ι : Type} [Fintype ι] (φ : PredicateDelta (Option ι)) (v : ι → (level β).toSet) :
    (∃ y : (level α).toSet, φ.eval ∅ (env (fun i => (toFun (v i)).1) y.1)) ↔
      ∃ y : (level β).toSet, φ.eval ∅ (env (fun i => (v i).1) y.1)

theorem WitnessClosed.collapseMap {α : Ordinal.{u}} {X : Set ZFSet.{u}} (hw : WitnessClosed ∅ X α)
    (sub : X ⊆ (level α).toSet) : ∃ β ≤ α, Nonempty (CollapseMap X α β) := by
  obtain ⟨β,j,ran,inv,e⟩ := WitnessClosed.condensation sub hw
  have be : collapsedPredicate X ∅ = ∅ := Set.ext fun _ => ⟨fun ⟨_,h,_⟩ => h,False.elim⟩
  simp only [be] at e
  have inj : Injective j := by
    intro x y eq
    have H := SigmaDef.eq.{u} (0 : Fin 2) 1
    have T := e H.choose ![x,y]
    exact (H.choose_spec β ∅ ⟨x.1,x.2⟩ _).1 (T.1 ((H.choose_spec α ∅ ⟨(j x).1,(j x).2⟩ (j ∘ ![x,y])).2 eq))
  have ce (t : (level β).toSet) : Hull.collapse X (j t).1 = t.1 := by
    have hm : (j t).1 ∈ X := ran ▸ Set.mem_range_self t
    obtain ⟨s,hs,es⟩ := inv ⟨(j t).1,hm⟩
    exact hs.symm.trans (congrArg Subtype.val (inj (Subtype.ext es)))
  refine ⟨β,?_,⟨⟨j,ran,ce,@e⟩⟩⟩
  by_contra! h
  let t : (level β).toSet := ⟨level α,level_mem_level h⟩
  have le := Hull.rank_collapse_le X (j t).1
  rw [ce t] at le
  exact not_le_of_gt (ZFSet.rank_lt_of_mem (j t).2) le

namespace CollapseMap
variable {X : Set ZFSet.{u}} {α β : Ordinal.{u}} (j : CollapseMap X α β)

theorem lift {ι : Type} [Fintype ι] (R : SigmaDef.Pred.{u} ι) (defR : SigmaDef R) (v : ι → (level β).toSet)
    (ne : (level β).toSet.Nonempty) : R α ∅ (j.toFun ∘ v) ↔ R β ∅ v := by
  obtain ⟨z,hz⟩ := ne
  refine ((defR.choose_spec α ∅ ⟨_,(j.toFun ⟨z,hz⟩).2⟩ _).symm.trans ?_)
  exact (j.elementary defR.choose v).trans (defR.choose_spec β ∅ ⟨z,hz⟩ v)

theorem fixes {S : Set ZFSet.{u}} (tr : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ S → y ∈ x → y ∈ S)
    (sx : S ⊆ X) {z : ZFSet.{u}} (hz : z ∈ S) :
    ∃ t : (level β).toSet, t.1 = z ∧ (j.toFun t).1 = z := by
  have h : z ∈ Set.range (fun x => (j.toFun x).1) := by rw [j.range_eq]; exact sx hz
  obtain ⟨t,ht⟩ := h
  exact ⟨t,(j.collapse_eq t).symm.trans ((congrArg (Hull.collapse X) ht).trans (Hull.collapse_fixed tr sx hz)),ht⟩

theorem nondecreasing (j : CollapseMap X α α) (x : (level α).toSet) : ¬ CanonicalOrder.before (j.toFun x).1 x.1 := by
  let r := fun a b : (level α).toSet => CanonicalOrder.before a.1 b.1
  letI : IsWellOrder _ r := CanonicalOrder.wellOrder α
  have mono (a b : (level α).toSet) : r a b → r (j.toFun a) (j.toFun b) :=
    (j.lift _ (SigmaDef.before (0 : Fin 2) 1) ![a,b] ⟨a.1,a.2⟩).2
  induction x using (IsWellFounded.wf (r := r)).induction with
  | h x ih => intro lt; exact ih (j.toFun x) lt (mono _ _ lt)

end CollapseMap
end Skolem
end
end Square.Jensen
