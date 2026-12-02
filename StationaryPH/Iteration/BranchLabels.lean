import StationaryPH.Iteration.CollapseCoordinate

namespace Collapse.Position
open Set Cardinal Ordinal Extraction.InternalSets Forcing Forcing.SetFormula
universe u
noncomputable section
variable {I : Type u} [LinearOrder I] {T : Tree I} {κ : Cardinal.{u}}

def SameHistory (p q : Position T) : Prop := ∀ z, p < z ↔ q < z

private theorem level_lt {p q : Position T} (h : p < q) : q.level < p.level := by
  refine lt_of_le_of_ne h.le.choose (fun he => h.ne ?_)
  obtain ⟨a,t⟩ := p; obtain ⟨b,s⟩ := q; change b = a at he; subst b
  exact congrArg (Position.mk a) ((T.refl _).symm.trans h.le.choose_spec)

private theorem cut_lt {a b : I} (h : b < a) (t : T.Node a) :
    (⟨a,t⟩ : Position T) < ⟨b,T.res h.le t⟩ :=
  lt_of_le_of_ne ⟨h.le,rfl⟩ (fun he => h.ne (congrArg Position.level he).symm)

theorem SameHistory.level_eq {p q : Position T} (h : SameHistory p q) : p.level = q.level := by
  have le (p q : Position T) (h : SameHistory p q) : p.level ≤ q.level := by
    apply le_of_not_gt; intro he
    have hl := (h _).1 (cut_lt he p.node)
    have hh := level_lt hl
    exact lt_irrefl q.level hh
  exact le_antisymm (le p q h) (le q p (fun z => (h z).symm))

theorem sameHistory_iff {a : I} (s t : T.Node a) :
    SameHistory ⟨a,s⟩ ⟨a,t⟩ ↔ T.history s = T.history t := by
  constructor
  · intro h; apply Subtype.ext; funext b
    exact ((h _).1 (cut_lt b.2 s)).le.choose_spec.symm
  · intro h
    have forward (s t : T.Node a) (h : T.history s = T.history t) (z : Position T) (hz : (⟨a,s⟩ : Position T) < z) :
        (⟨a,t⟩ : Position T) < z := by
      have hl : z.level < a := level_lt hz
      have eq := congrArg (fun b : T.History a => b.1 ⟨z.level,hl⟩) h
      exact lt_of_le_of_ne ⟨hl.le,eq.symm.trans hz.le.choose_spec⟩ (fun he => hl.ne (congrArg Position.level he).symm)
    exact fun z => ⟨forward s t h z,forward t s h.symm z⟩

variable (idx : Position T ↪ κ.ord.toType)
def Earlier (p q : Position T) : Prop := SameHistory p q ∧ idx p < idx q

theorem earlier_wf : WellFounded (Earlier idx) := Subrelation.wf (fun {_ _} h => h.2) (InvImage.wf idx wellFounded_lt)

/-- The ordinal label of each node inside its fiber over all earlier levels. -/
def labelSet (p : Position T) : ZFSet.{u} := collapse (Earlier idx) (earlier_wf idx) p

private theorem indexed_fiber {a : I} (H : T.History a) (hc : #(T.Fiber H) = κ) :
    ∃ e : T.Fiber H ≃ κ.ord.toType, ∀ x y, e x < e y ↔ idx ⟨a,x.1⟩ < idx ⟨a,y.1⟩ := by
  let f (x : T.Fiber H) := idx ⟨a,x.1⟩
  have inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (eq_of_heq (Position.mk.inj (idx.injective h)).2)
  let S := Set.range f
  let k : T.Fiber H ≃ S := Equiv.ofInjective f inj
  have card : #S = κ := (Cardinal.mk_congr k).symm.trans hc
  have eqn : typeLT S = typeLT κ.ord.toType := by
    apply le_antisymm
    · exact Ordinal.type_le_iff'.2 ⟨(OrderEmbedding.subtype S).ltEmbedding⟩
    · rw [Ordinal.type_toType]; exact (congrArg Cardinal.ord card).ge.trans (Cardinal.ord_le_type _)
  let o := OrderIso.ofRelIsoLT (Classical.choice (Ordinal.type_eq.1 eqn))
  exact ⟨k.trans o.toEquiv,fun x y => o.lt_iff_lt⟩

theorem labelSet_fiber {a : I} (H : T.History a) (hc : #(T.Fiber H) = κ) :
    ∃ e : T.Fiber H ≃ κ.ord.toType, ∀ t, labelSet idx ⟨a,t.1⟩ = ordinalValue (e t) := by
  obtain ⟨e,he⟩ := indexed_fiber idx H hc
  let g (i : κ.ord.toType) : Position T := ⟨a,(e.symm i).1⟩
  have pred (p : Position T) (i : κ.ord.toType) : Earlier idx p (g i) ↔ ∃ j < i, g j = p := by
    constructor
    · rintro ⟨h,hl⟩; rcases p with ⟨b,t⟩
      have hb : b = a := h.level_eq
      subst b
      let x : T.Fiber H := ⟨t,((sameHistory_iff _ _).1 h).trans (e.symm i).2⟩
      exact ⟨e x,by simpa using (he x (e.symm i)).2 hl,by simp [g,x]⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨(sameHistory_iff _ _).2 ((e.symm j).2.trans (e.symm i).2.symm),(he _ _).1 (by simpa using hj)⟩
  have lbl (i) : labelSet idx (g i) = ordinalValue i := by
    induction i using (wellFounded_lt (α := κ.ord.toType)).induction with
    | h i ih =>
      apply ZFSet.ext; intro z
      rw [labelSet,mem_collapse,mem_ordinalValue_iff]
      constructor
      · rintro ⟨p,hp,eq⟩; obtain ⟨j,hj,rfl⟩ := (pred p i).1 hp
        exact ⟨j,hj,(ih j hj).symm.trans eq⟩
      · rintro ⟨j,hj,rfl⟩
        exact ⟨g j,(pred _ i).2 ⟨j,hj,rfl⟩,ih j hj⟩
  exact ⟨e,fun t => by simpa [g] using lbl (e t)⟩

variable (hc : ∀ a (H : T.History a), #(T.Fiber H) = κ)

def ordinalLabel {a : I} (t : T.Node a) : κ.ord.toType :=
  (labelSet_fiber idx (T.history t) (hc _ _)).choose ⟨t,rfl⟩

theorem ordinalLabel_val {a : I} (t : T.Node a) : ordinalValue (ordinalLabel idx hc t) = labelSet idx ⟨a,t⟩ :=
  ((labelSet_fiber idx (T.history t) (hc _ _)).choose_spec ⟨t,rfl⟩).symm

theorem ordinalLabel_bijective (a : I) (H : T.History a) : Function.Bijective (fun t : T.Fiber H => ordinalLabel idx hc t.1) := by
  obtain ⟨e,he⟩ := labelSet_fiber idx H (hc a H)
  have eq : (fun t : T.Fiber H => ordinalLabel idx hc t.1) = e := funext fun t => ordinalValue_injective ((ordinalLabel_val idx hc _).trans (he t))
  rw [eq]; exact e.bijective

end
end Collapse.Position
