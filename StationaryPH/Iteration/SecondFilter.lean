import StationaryPH.Forcing.NameProjection
import StationaryPH.Iteration.MasterIteration

namespace Forcing.ForcingProjection
universe u
noncomputable section
variable {P S : Type u} [Preorder P] [Preorder S] (π : ForcingProjection S P)

/-- A forcing projection preserves and reflects subset for names from the first forcing. -/
theorem subset_iff (a b : Name P) (s : S) :
    (π.name a).ForcesSubset (π.name b) s ↔ a.ForcesSubset b (π.map s) := by
  constructor
  · intro h x q hq hx
    apply Name.forcesMem_of_dense
    intro t ht
    obtain ⟨v,hv,ht'⟩ := π.lift s t (ht.trans hq)
    have hab := h (π.name x) v hv ((π.mem_iff _ _ _).2 (Name.forcesMem_mono (ht'.trans ht) hx))
    exact ⟨π.map v,ht',(π.mem_iff _ _ _).1 hab⟩
  · intro h x q hq hx
    apply Name.forcesMem_of_dense
    intro t ht
    obtain ⟨v,hv,y,hy,eq⟩ := π.member_locally a x hx t ht
    have hb := h y _ (π.mono (hv.trans (ht.trans hq))) hy
    exact ⟨v,hv,Name.forcesMem_congr (Name.forcesEq_symm eq) (Name.forcesEq_refl _ _) ((π.mem_iff _ _ _).2 hb)⟩

end
end Forcing.ForcingProjection

namespace Forcing.NameIteration
open Set
universe u
noncomputable section
variable {S : Type u} [Preorder S] [OrderTop S] (D m : Name S)

def firstProjection : ForcingProjection (Condition D m) S :=
  ⟨Condition.first,fun _ _ h => h.1,
    fun q s hs => ⟨q.restrict D m s hs,q.restrict_le D m s hs,le_rfl⟩⟩

private abbrev Tag := Σ p : Condition D m, {i : D.index //
  p.first ≤ D.condition i ∧ (D.child i).ForcesSubset (p.second D m) p.first}

/-- The name for the upward closure of the second coordinates. -/
def secondFilter : Name (Condition D m) :=
  .mk (Tag D m) (fun e => (firstProjection D m).name (D.child e.2.1)) Sigma.fst

/-- Each member of the second filter is locally represented by a first-stage name. -/
theorem member_secondFilter {x : Name (Condition D m)} {p : Condition D m}
    (hx : x.ForcesMem (secondFilter D m) p) (q : Condition D m) (hq : q ≤ p) :
    ∃ t ≤ q, ∃ a : Name S, a.ForcesMem D t.first ∧ a.ForcesSubset (t.second D m) t.first ∧
      x.ForcesEq ((firstProjection D m).name a) t := by
  obtain ⟨t,ht,⟨v,⟨i,hi,hs⟩⟩,hv,he⟩ := hx q hq
  have htv : t ≤ v := hv
  refine ⟨t,ht,D.child i,?_,Name.forcesSubset_trans (Name.forcesSubset_mono htv.1 hs) htv.2,he⟩
  apply Name.forcesMem_iff.2
  exact fun s le => ⟨s,le_rfl,i,le.trans (htv.1.trans hi),Name.forcesEq_refl _ _⟩

/-- Any condition above the second coordinate is in the second filter. -/
theorem secondFilter_mem {a : Name S} (q : Condition D m) (hd : a.ForcesMem D q.first)
    (hs : a.ForcesSubset (q.second D m) q.first) : ((firstProjection D m).name a).ForcesMem (secondFilter D m) q := by
  intro p hp
  obtain ⟨s,hs',i,hi,he⟩ := Name.forcesMem_iff.1 hd p.first hp.1
  let t := p.restrict D m s hs'
  have ht : t ≤ p := p.restrict_le D m s hs'
  have sub := Name.forcesSubset_trans (Name.forcesSubset_of_eq (Name.forcesEq_symm he))
    (Name.forcesSubset_trans (Name.forcesSubset_mono (hs'.trans hp.1) hs) (Name.forcesSubset_mono hs' hp.2))
  exact ⟨t,ht,⟨t,⟨i,hi,sub⟩⟩,le_rfl,((firstProjection D m).eq_iff _ _ t).2 he⟩

theorem secondFilter_mem_of_master {a : Name S} (hd : a.ForcesMem D ⊤) (hs : a.ForcesSubset m ⊤) :
    ((firstProjection D m).name a).ForcesMem (secondFilter D m) ⊤ :=
  secondFilter_mem D m ⊤ hd hs

theorem secondFilter_subset (p : Condition D m) :
    (secondFilter D m).ForcesSubset ((firstProjection D m).name D) p := by
  intro x q _ hx
  apply Name.forcesMem_of_dense
  intro t ht
  obtain ⟨v,hv,a,hd,_,he⟩ := member_secondFilter D m hx t ht
  exact ⟨v,hv,Name.forcesMem_congr (Name.forcesEq_symm he) (Name.forcesEq_refl _ _)
    (((firstProjection D m).mem_iff _ _ _).2 hd)⟩

/-- Upward closure for the reverse-inclusion order. -/
theorem secondFilter_up {x y : Name (Condition D m)} {p : Condition D m}
    (hx : x.ForcesMem (secondFilter D m) p) (hy : y.ForcesMem ((firstProjection D m).name D) p)
    (hxy : y.ForcesSubset x p) : y.ForcesMem (secondFilter D m) p := by
  let π := firstProjection D m
  apply Name.forcesMem_of_dense
  intro t ht
  obtain ⟨v,hv,a,_,ha,eqx⟩ := member_secondFilter D m hx t ht
  obtain ⟨w,hw,b,hb,eqy⟩ := π.member_locally D y hy v (hv.trans ht)
  have ba := (π.subset_iff b a w).1 (Name.forcesSubset_trans (Name.forcesSubset_of_eq (Name.forcesEq_symm eqy))
    (Name.forcesSubset_trans (Name.forcesSubset_mono (hw.trans (hv.trans ht)) hxy) (Name.forcesSubset_of_eq (Name.forcesEq_mono hw eqx))))
  have H := secondFilter_mem D m w hb (Name.forcesSubset_trans ba (Name.forcesSubset_trans (Name.forcesSubset_mono hw.1 ha) hw.2))
  exact ⟨w,hw.trans hv,Name.forcesMem_congr (Name.forcesEq_symm eqy) (Name.forcesEq_refl _ _) H⟩

/-- Every two members have a common stronger member on a dense set of conditions. -/
theorem secondFilter_dir (hm : m.ForcesMem D ⊤) {x y : Name (Condition D m)} {p : Condition D m}
    (hx : x.ForcesMem (secondFilter D m) p) (hy : y.ForcesMem (secondFilter D m) p)
    (t : Condition D m) (ht : t ≤ p) : ∃ w ≤ t, ∃ z : Name (Condition D m),
      z.ForcesMem (secondFilter D m) w ∧ x.ForcesSubset z w ∧ y.ForcesSubset z w := by
  let π := firstProjection D m
  obtain ⟨v,hv,a,_,ha,exa⟩ := member_secondFilter D m hx t ht
  obtain ⟨w,hw,b,_,hb,eyb⟩ := member_secondFilter D m hy v (hv.trans ht)
  refine ⟨w,hw.trans hv,π.name (w.second D m),secondFilter_mem D m w (second_mem D m hm w) (Name.forcesSubset_refl _ _),?_,?_⟩
  · exact Name.forcesSubset_trans (Name.forcesSubset_of_eq (Name.forcesEq_mono hw exa))
      ((π.subset_iff _ _ _).2 (Name.forcesSubset_trans (Name.forcesSubset_mono hw.1 ha) hw.2))
  · exact Name.forcesSubset_trans (Name.forcesSubset_of_eq eyb) ((π.subset_iff _ _ _).2 hb)

/-- The second generic filter meets each dense set named in the first extension. -/
theorem secondFilter_meets (hm : m.ForcesMem D ⊤) (U : Name S) (s : S)
    (dense : ∀ (a : Name S) (t : S), t ≤ s → a.ForcesMem D t →
      ∃ v ≤ t, ∃ b : Name S, b.ForcesMem D v ∧ b.ForcesMem U v ∧ a.ForcesSubset b v)
    (q : Condition D m) (hq : q.first ≤ s) : ∃ t ≤ q, ∃ b : Name (Condition D m),
      b.ForcesMem (secondFilter D m) t ∧ b.ForcesMem ((firstProjection D m).name U) t := by
  obtain ⟨v,hv,b,hd,hu,hsub⟩ := dense (q.second D m) q.first hq (second_mem D m hm q)
  obtain ⟨t,ht,he⟩ := represent D m hd (Name.forcesSubset_trans (Name.forcesSubset_mono hv q.master) hsub) v le_rfl
  have sub := Name.forcesSubset_of_eq he
  exact ⟨t,⟨ht.trans hv,Name.forcesSubset_trans (Name.forcesSubset_mono ht hsub) sub⟩,
    (firstProjection D m).name b,secondFilter_mem D m t (Name.forcesMem_mono ht hd) sub,
    ((firstProjection D m).mem_iff _ _ _).2 (Name.forcesMem_mono ht hu)⟩

end
end Forcing.NameIteration
