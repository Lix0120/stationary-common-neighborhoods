import StationaryPH.Forcing.QuotientNames

namespace Forcing.ForcingProjection.QuotientNames
open Set FirstOrder SetFormula Extraction.InternalSets Threading.Checked Cardinal
universe u
noncomputable section
variable {P Q I : Type u} [Preorder P] [OrderTop P] [Preorder Q] {π : ForcingProjection Q P}
variable {T : Set (Name P)} {M : Set ZFSet.{u}} {m : Threading.Checked.Ground T M}
variable (C : QuotientNames π m I)

private abbrev ix (i : I) := m.checkedName (C.idx i)
private abbrev el (x : Q) := m.checkedName (C.obj x)

private theorem allIdx {α : Type} (v : α) (B : Body α) (ρ : α → T) (hp : ρ v = C.idxSet) (p : P) :
    Holds T (allIn v B) ρ p ↔ ∀ i, Holds T (B Sum.inl (.inr ())) (addArg ρ (C.ix i)) p :=
  allIn_iff _ _ (fun _ => rfl) _ _ _ (hp ▸ C.idx_eq) p

private theorem allObj {α : Type} (v : α) (B : Body α) (ρ : α → T) (hp : ρ v = C.objSet) (p : P) :
    Holds T (allIn v B) ρ p ↔ ∀ x, Holds T (B Sum.inl (.inr ())) (addArg ρ (C.el x)) p :=
  allIn_iff _ _ (fun _ => rfl) _ _ _ (hp ▸ C.obj_eq) p

private theorem exObj {α : Type} (v : α) (B : Body α) (ρ : α → T) (hp : ρ v = C.objSet) (p : P) :
    Holds T (exIn v B) ρ p ↔ ∀ s ≤ p, ∃ r ≤ s, ∃ x, Holds T (B Sum.inl (.inr ())) (addArg ρ (C.el x)) r :=
  exIn_iff _ _ (fun _ => rfl) _ _ _ (hp ▸ C.obj_eq) p

private theorem admissible {x : Q} {s : P} (hs : s ≤ π.map x) : (C.el x).1.ForcesMem C.quotient.1 s :=
  (C.checked_quotient x s).2 fun t ht => ⟨t,le_rfl,ht.trans hs⟩

theorem lower_of_forced {p₀ : P} (a : T) (H : Holds T lowerF (C.env a) p₀) (i : I) (x y : Q) (hxy : x ≤ y)
    (s : P) (hs : s ≤ p₀) (hx : s ≤ π.map x) (d : C.dval a i y s) : C.dval a i x s := by
  have h := (C.allIdx _ _ _ rfl p₀).1 H i
  have h := (C.allObj _ _ _ rfl p₀).1 h x
  have h := (C.allObj _ _ _ rfl p₀).1 h y
  have le := (C.checked_order x y s).2 hxy
  have z := h s hs ((holds_inf ..).2 ⟨(holds_inf ..).2 ⟨C.admissible hx,(holds_edgeF ..).2 le⟩,(holds_edgeF ..).2 d⟩)
  exact (holds_edgeF ..).1 z

theorem dense_of_forced {p₀ : P} (a : T) (H : Holds T denseF (C.env a) p₀) (i : I) (x : Q)
    (s : P) (hs : s ≤ p₀) (hx : s ≤ π.map x) : ∃ r ≤ s, ∃ y ≤ x, r ≤ π.map y ∧ C.dval a i y r := by
  have h := (C.allIdx _ _ _ rfl p₀).1 H i
  have h := (C.allObj _ _ _ rfl p₀).1 h x
  have z := h s hs (C.admissible hx)
  obtain ⟨t,ht,y,hy⟩ := (C.exObj _ _ _ rfl s).1 z s le_rfl
  obtain ⟨couple,d⟩ := (holds_inf ..).1 hy
  obtain ⟨g,le⟩ := (holds_inf ..).1 couple
  obtain ⟨r,hr,he⟩ := (C.checked_quotient y t).1 g t le_rfl
  exact ⟨r,hr.trans ht,y,(C.checked_order y x t).1 ((holds_edgeF ..).1 le),he,
    forces_mono _ _ _ _ hr ((holds_edgeF ..).1 d)⟩

/-- Below every condition, the forcing relation gives distributivity of Q/G for every indexed name. -/
theorem forces_intersection {κ : Cardinal.{u}} (dis : Descent.Distributive κ Q) (hI : #I < κ) (a : T) (s₀ : P) :
    Holds T ((lowerF ⊓ denseF).imp intersectionF) (C.env a) s₀ := by
  intro p₀ _ H
  obtain ⟨l,d⟩ := (holds_inf ..).1 H
  apply (C.allObj _ _ _ rfl p₀).2
  intro x p hp hx
  apply (C.exObj _ _ _ rfl p).2
  intro s hs
  obtain ⟨t,ht,e⟩ := (C.checked_quotient x p).1 hx s hs
  obtain ⟨r,hr,y,hy,ey,all⟩ := π.quotient_dense_intersection dis hI (C.dval a)
    (fun _ _ _ _ h => forces_mono _ _ _ _ h) (C.lower_of_forced a l) (C.dense_of_forced a d) x t (ht.trans (hs.trans hp)) e
  refine ⟨r,hr.trans ht,y,(holds_inf ..).2 ⟨(holds_inf ..).2 ⟨C.admissible ey,(holds_edgeF ..).2 ((C.checked_order y x r).2 hy)⟩,?_⟩⟩
  exact (C.allIdx _ _ _ rfl r).2 (fun i => (holds_edgeF ..).2 (all i))

end
end Forcing.ForcingProjection.QuotientNames
