import StationaryPH.Square.RangeCollapse

namespace Square.Jensen.WitnessHulls
open Set FirstOrder Forcing Forcing.SetFormula Hull
open Constructible (ordinal)
universe u
noncomputable section
variable {φ : predicateLanguage.Sentence} {B : ZFSet.{u}} {a b c u₀ v w : Ordinal.{u}}

/-- The inverse collapse at a proper limit point of a row. -/
structure IsTransition (s : WitnessHulls φ B a u₀) (_t : WitnessHulls φ B b v)
    (j : (level u₀).toSet ↪ₑ[setLanguage] (level v).toSet) : Prop where
  lt : a < b
  ord : MapsOrdinal j a b
  parameter : (j ⟨B ∩ ordinal a,s.witness.2.1⟩).1 = B ∩ ordinal b
  range : ∃ θ : Ordinal.{u}, point v b (seeds B b) θ = a ∧ (∀ i < θ, point v b (seeds B b) i < a) ∧
    Set.range (fun x : (level u₀).toSet => (j x).1) = stage v b (seeds B b) θ

theorem exists_transition (s : WitnessHulls φ B a u₀) (t : WitnessHulls φ B b v)
    (lt : a < b) (acc : Square.Acc (Hull.row v b (seeds B b)) a) :
    ∃ j, IsTransition s t j := by
  obtain ⟨u',s',j,m,bb,_,θ,_,eq,low,ran⟩ := t.limit lt acc
  obtain rfl := s.unique s'
  exact ⟨j,lt,m,bb,θ,eq,low,ran⟩

theorem IsTransition.unique {s : WitnessHulls φ B a u₀} {t : WitnessHulls φ B b v}
    {j k} (h : IsTransition s t j) (g : IsTransition s t k) : j = k := by
  obtain ⟨i,hi,li,ri⟩ := h.range
  obtain ⟨n,hn,ln,rn⟩ := g.range
  have eq : i = n := le_antisymm (le_of_not_gt (fun h => (li n h).ne hn)) (le_of_not_gt fun h => (ln i h).ne hi)
  exact eq_of_range (transitive_level _) (ri.trans ((congrArg (stage v b (seeds B b)) eq).trans rn.symm))

theorem IsTransition.comp {s : WitnessHulls φ B a u₀} {t : WitnessHulls φ B b v} {r : WitnessHulls φ B c w}
    {j k} (g : IsTransition t r k) (h : IsTransition s t j) : IsTransition s r (k.comp j) := by
  obtain ⟨i,hi,li,ri⟩ := h.range
  obtain ⟨θ,hθ,lθ,_⟩ := g.range
  have im := image_seeds t.witness k g.ord g.parameter
  have stages (n : Ordinal.{u}) (lt : ∀ p < n, point w c (seeds B c) p < b) :
      Hull.image k (stage v b (seeds B b) n) = stage w c (seeds B c) n ∧
      point v b (seeds B b) n = point w c (seeds B c) n := by
    have H := g.ord.image_stage k (seeds B b : Set _) t.seeds_subset n (im.symm ▸ lt)
    rw [im] at H; exact H
  have bound : i < θ := lt_of_not_ge fun he => not_le_of_gt h.lt
    (((stages θ lθ).2.trans hθ).ge.trans ((point_mono t.witness.1.le t.seeds_subset he).trans hi.le))
  have ss := stages i (fun p hp => lθ p (hp.trans bound))
  have eq (x : (level u₀).toSet) : (k.comp j x).1 = (k (j x)).1 := rfl
  have move {x : (level u₀).toSet} {y : (level v).toSet} (e : (j x).1 = y.1) :
      (k.comp j x).1 = (k y).1 := congrArg (fun z => (k z).1) (Subtype.ext e)
  refine ⟨h.lt.trans g.lt,⟨h.ord.below,fun ξ lt => ?_,?_⟩,?_,i,ss.2.symm.trans hi,?_,?_⟩
  · exact (move (y := mark ((lt.trans h.lt).trans g.ord.below)) (h.ord.fixes _ lt)).trans (g.ord.fixes _ (lt.trans h.lt))
  · exact (move (y := mark g.ord.below) h.ord.sends).trans g.ord.sends
  · exact (move (y := ⟨_,t.witness.2.1⟩) h.parameter).trans g.parameter
  · exact fun p hp => (stages p (fun z hz => lθ z ((hz.trans hp).trans bound))).2.ge.trans_lt (li p hp)
  · apply Eq.trans _ ss.1
    rw [← ri]
    ext y
    exact ⟨fun ⟨x,e⟩ => ⟨j x,⟨x,rfl⟩,e⟩,fun ⟨z,⟨x,e⟩,hy⟩ => ⟨x,(move e).trans hy⟩⟩

end
end Square.Jensen.WitnessHulls
