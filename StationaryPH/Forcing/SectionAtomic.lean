import StationaryPH.Forcing.ProductProjection

namespace Forcing
open Set FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {P Q R : Type u} [Preorder P] [Preorder Q] [Preorder R]

namespace Name
abbrev Matches {T : Type u} [Preorder T] (a b : Name T) (p : T) :=
  ∃ j : b.index, p ≤ b.condition j ∧ a.ForcesEq (b.child j) p

private def Side {T : Type u} [Preorder T] (a b : Name T) (p : T) :=
  ∀ i : a.index, ∀ q ≤ p, q ≤ a.condition i → ∃ r ≤ q, (a.child i).Matches b r

private def Missing {T : Type u} [Preorder T] (a b : Name T) (p : T) :=
  ∃ i : a.index, p ≤ a.condition i ∧ ∀ q ≤ p, ¬ (a.child i).Matches b q

private theorem eq_sides {T : Type u} [Preorder T] (a b : Name T) (p : T) :
    a.ForcesEq b p ↔ a.Side b p ∧ b.Side a p := by
  cases a with | mk I a s =>
    cases b with | mk J b t =>
      constructor
      · intro h; refine ⟨h.1,?_⟩; intro j q hq ht
        obtain ⟨r,hr,i,hs,he⟩ := h.2 j q hq ht
        exact ⟨r,hr,i,hs,forcesEq_symm he⟩
      · rintro ⟨h,h'⟩; refine ⟨h,?_⟩; intro j q hq ht
        obtain ⟨r,hr,i,hs,he⟩ := h' j q hq ht
        exact ⟨r,hr,i,hs,forcesEq_symm he⟩

private theorem eqDecider_cases {T : Type u} [Preorder T] (a b : Name T) (p : T) (hp : p ∈ a.eqDeciders b) :
    a.ForcesEq b p ∨ a.Missing b p ∨ b.Missing a p := by
  cases a with | mk I a s =>
    cases b with | mk J b t =>
      rcases hp with h | ⟨i,ht,hn⟩ | ⟨j,ht,hn⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨i,ht,fun r hr ⟨j,hj,he⟩ => hn r hr j hj he⟩)
      · exact Or.inr (Or.inr ⟨j,ht,fun r hr ⟨i,hi,he⟩ => hn r hr i hi (forcesEq_symm he)⟩)

end Name

namespace PartialProduct
variable (A : PartialProduct M P Q R)

abbrev sectionOf (b : Name R) := b.sectionName A.π A.G

/-- Positive forcing and forced negation descend to the second coordinate after G. -/
structure Tracks (F : R → Prop) (H : Q → Prop) : Prop where
  pos : ∀ s, (A.π s).1 ∈ A.G → F s → H (A.π s).2
  neg : ∀ s, (A.π s).1 ∈ A.G → (∀ t ≤ s, ¬ F t) → ∀ q ≤ (A.π s).2, ¬ H q

private abbrev EqTracks (a b : Name R) :=
  A.Tracks (a.ForcesEq b) ((A.sectionOf a).ForcesEq (A.sectionOf b))

private theorem eq_symm {a b : Name R} (h : A.EqTracks a b) : A.EqTracks b a :=
  ⟨fun s hs he => Name.forcesEq_symm (h.pos s hs (Name.forcesEq_symm he)),
    fun s hs hn q hq he => h.neg s hs (fun t ht h => hn t ht (Name.forcesEq_symm h)) q hq (Name.forcesEq_symm he)⟩

private theorem match_mem {a b : Name R} (ha : a.code A.r ∈ M) (hb : b.code A.r ∈ M) :
    subsetCode A.r {s | a.Matches b s} ∈ M := by
  let env : Fin 4 → M := ![⟨ZFSet.range A.r,A.pR.carrier⟩,⟨orderCode A.r,A.pR.order⟩,⟨_,ha⟩,⟨_,hb⟩]
  apply A.pR.subset_mem_of_formula A.model (matchingTag (.inr 0) (.inr 1) (.inr 2) (.inr 3) (.inl ())) env
  intro s
  exact realize_matchingTag A.hr A.model A.pR _ _ _ _ _ _ rfl rfl a b s rfl rfl rfl

private theorem section_matches (a b : Name R) (q : Q) :
    (A.sectionOf a).Matches (A.sectionOf b) q ↔ ∃ j : b.index, (A.π (b.condition j)).1 ∈ A.G ∧
      q ≤ (A.π (b.condition j)).2 ∧ (A.sectionOf a).ForcesEq (A.sectionOf (b.child j)) q := by
  cases b with | mk J b t =>
    exact ⟨fun ⟨⟨j,hj⟩,ht,he⟩ => ⟨j,hj,ht,he⟩,fun ⟨j,hj,ht,he⟩ => ⟨⟨j,hj⟩,ht,he⟩⟩

private theorem matches_pos {a b : Name R} (ha : a.code A.r ∈ M) (hb : b.code A.r ∈ M)
    (ih : ∀ j : b.index, A.EqTracks a (b.child j)) {s : R} (hs : (A.π s).1 ∈ A.G)
    (hd : ∀ t ≤ s, ∃ z ≤ t, a.Matches b z) (q : Q) (hq : q ≤ (A.π s).2) :
    ∃ t ≤ q, (A.sectionOf a).Matches (A.sectionOf b) t := by
  obtain ⟨t,_,⟨j,ht,he⟩,hG,htq⟩ := A.project_dense (A.match_mem ha hb) s hs hd q hq
  have le := A.π.monotone ht
  exact ⟨_,htq,(A.section_matches a b _).2 ⟨j,A.generic.up le.1 hG,le.2,(ih j).pos _ hG he⟩⟩

private theorem matches_neg {a b : Name R} (ih : ∀ j : b.index, A.EqTracks a (b.child j))
    {s : R} (hs : (A.π s).1 ∈ A.G) (hn : ∀ t ≤ s, ¬ a.Matches b t) :
    ∀ q ≤ (A.π s).2, ¬ (A.sectionOf a).Matches (A.sectionOf b) q := by
  intro q hq H
  obtain ⟨j,hj,ht,he⟩ := (A.section_matches a b q).1 H
  obtain ⟨p,hp,hps,hpj⟩ := A.generic.dir _ hs _ hj
  let u := A.π.symm (p,q)
  have hu : u ≤ s := A.π.le_iff_le.1 (by simpa [u] using And.intro hps hq)
  have huc : u ≤ b.condition j := A.π.le_iff_le.1 (by simpa [u] using And.intro hpj ht)
  exact (ih j).neg u (by simpa [u] using hp)
    (fun t ht h => hn t (ht.trans hu) ⟨j,ht.trans huc,h⟩) q (by simp [u]) he

private theorem side_iff (a b : Name R) (q : Q) :
    (A.sectionOf a).Side (A.sectionOf b) q ↔ ∀ i : a.index, (A.π (a.condition i)).1 ∈ A.G →
      ∀ t ≤ q, t ≤ (A.π (a.condition i)).2 → ∃ u ≤ t, (A.sectionOf (a.child i)).Matches (A.sectionOf b) u := by
  cases a with | mk I a s =>
    exact ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i.1 i.2⟩

private theorem side_pos {a b : Name R} (ha : a.code A.r ∈ M) (hb : b.code A.r ∈ M)
    (ih : ∀ i : a.index, ∀ j : b.index, A.EqTracks (a.child i) (b.child j))
    {s : R} (hs : (A.π s).1 ∈ A.G) (hside : a.Side b s) :
    (A.sectionOf a).Side (A.sectionOf b) (A.π s).2 := by
  apply (A.side_iff a b _).2
  intro i hi t ht hc
  obtain ⟨p,hp,hps,hpc⟩ := A.generic.dir _ hs _ hi
  let u := A.π.symm (p,t)
  have hu : u ≤ s := A.π.le_iff_le.1 (by simpa [u] using And.intro hps ht)
  have hc' : u ≤ a.condition i := A.π.le_iff_le.1 (by simpa [u] using And.intro hpc hc)
  have hai := (coordinates_mem A.model.transitive ha (a.pair_mem_code A.r i)).1
  exact A.matches_pos hai hb (ih i) (s := u) (by simpa [u] using hp)
    (fun r hr => hside i r (hr.trans hu) (hr.trans hc')) t (by simp [u])

private theorem missing_neg {a b : Name R} (ih : ∀ i : a.index, ∀ j : b.index, A.EqTracks (a.child i) (b.child j))
    {s : R} (hs : (A.π s).1 ∈ A.G) (h : a.Missing b s) :
    ¬ (A.sectionOf a).Side (A.sectionOf b) (A.π s).2 := by
  intro H
  obtain ⟨i,hi,hn⟩ := h
  have le := A.π.monotone hi
  obtain ⟨q,hq,hm⟩ := (A.side_iff a b _).1 H i (A.generic.up le.1 hs) _ le_rfl le.2
  exact A.matches_neg (ih i) hs hn q hq hm

/-- Descent of atomic equality and forced inequality for the actual section names. -/
theorem section_eq (a b : Name R) (ha : a.code A.r ∈ M) (hb : b.code A.r ∈ M) :
    A.Tracks (a.ForcesEq b) ((A.sectionOf a).ForcesEq (A.sectionOf b)) := by
  induction a generalizing b with
  | mk I a c ih =>
    let x := Name.mk I a c
    have hchild {t : Name R} (ht : t.code A.r ∈ M) (i : t.index) :=
      (coordinates_mem A.model.transitive ht (t.pair_mem_code A.r i)).1
    have ih' (i : x.index) (j : b.index) : A.EqTracks (x.child i) (b.child j) :=
      ih i _ (hchild ha i) (hchild hb j)
    have rev i j := A.eq_symm (ih' j i)
    constructor
    · intro s hs he
      obtain ⟨h,k⟩ := (Name.eq_sides x b s).1 he
      exact (Name.eq_sides _ _ _).2 ⟨A.side_pos ha hb ih' hs h,A.side_pos hb ha rev hs k⟩
    · intro s hs hn q hq H
      have hdec := (A.pR.atomicDefinability A.model A.hr).eq x ha b hb
      obtain ⟨r,hr,hrD,hG,hrq⟩ := A.project_dense hdec s hs (fun t _ => x.eqDeciders_dense b t) q hq
      obtain ⟨h,k⟩ := (Name.eq_sides _ _ _).1 (Name.forcesEq_mono hrq H)
      rcases Name.eqDecider_cases x b r hrD with he | he | he
      · exact hn r hr he
      · exact A.missing_neg ih' hG he h
      · exact A.missing_neg rev hG he k

/-- Descent of membership and forced nonmembership for the actual section names. -/
theorem section_mem (a b : Name R) (ha : a.code A.r ∈ M) (hb : b.code A.r ∈ M) :
    A.Tracks (a.ForcesMem b) ((A.sectionOf a).ForcesMem (A.sectionOf b)) := by
  have ih (j : b.index) := A.section_eq a (b.child j) ha ((coordinates_mem A.model.transitive hb (b.pair_mem_code A.r j)).1)
  constructor
  · intro s hs h
    exact Name.forcesMem_iff.2 (A.matches_pos ha hb ih hs (Name.forcesMem_iff.1 h))
  · intro s hs hn t ht h
    obtain ⟨q,hq,H⟩ := Name.forcesMem_iff.1 h t le_rfl
    apply A.matches_neg ih hs _ q (hq.trans ht) H
    intro r hr ⟨j,hj,he⟩
    exact hn r hr (Name.forcesMem_iff.2 fun u hu => ⟨u,le_rfl,j,hu.trans hj,Name.forcesEq_mono hu he⟩)

end PartialProduct
end
end Forcing
