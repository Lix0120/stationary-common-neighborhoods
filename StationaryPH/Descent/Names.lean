import StationaryPH.Descent.Decisions
import StationaryPH.Forcing.Restriction
import StationaryPH.InternalSets

namespace Descent

open Set Cardinal Extraction Extraction.InternalSets Forcing
universe u
variable {κ Λ : Cardinal.{u}} {P : Type u} [Preorder P] [OrderTop P]

noncomputable def entry (a : κ.ord.toType × Λ.ord.toType) := ZFSet.pair (ordinalValue a.1) (ordinalValue a.2)

def assigned (f : Name P) (p : P) (x : κ.ord.toType) (i : Λ.ord.toType) :=
  Name.ForcesMem (check (entry (x,i))) f p

/-- The bounded-existential forcing clause for totality on the checked ordinals. -/
def TotalOn (f : Name P) (p : P) (κ Λ : Cardinal.{u}) : Prop :=
  ∀ q ≤ p, ∀ x : κ.ord.toType, ∃ r ≤ q, ∃ i : Λ.ord.toType, assigned f r x i

/-- The ground-model restrictions in (2.1). -/
def StationaryRestrictions (c : PairColoring κ.ord.toType Λ.ord.toType) (f : Name P) : Prop :=
  ∀ p (t : Set (κ.ord.toType × Λ.ord.toType)), #t ≤ Λ →
    Name.ForcesSubset (check (subsetCode entry t)) f p → Stationary (constraints c t)

private theorem stationary_of_restrictions {f : Name P} {c : PairColoring κ.ord.toType Λ.ord.toType}
    (h : StationaryRestrictions c f) (p : P) (t : Set (κ.ord.toType × Λ.ord.toType))
    (ht : #t ≤ Λ) (hdec : ∀ a ∈ t, assigned f p a.1 a.2) : Stationary (constraints c t) := by
  apply h p t ht
  apply (forcesSubset_check_left _ _ _).mpr
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_subsetCode.mp hz
  exact hdec a ha

private def goodName (c : PairColoring κ.ord.toType Λ.ord.toType) (f : Name P)
    (i : Λ.ord.toType) : SubsetName P κ.ord.toType :=
  {a | goodClass (assigned f) c a.2 i a.1}

private theorem goodName_forces (c : PairColoring κ.ord.toType Λ.ord.toType) (f : Name P)
    (i : Λ.ord.toType) (x : κ.ord.toType) (p : P) :
    Name.ForcesMem (check (ordinalValue x)) ((goodName c f i).toName ordinalValue) p ↔
      goodClass (assigned f) c p i x := by
  rw [← SubsetName.forces_iff_mem _ ordinalValue_injective]
  constructor
  · intro h
    have dense (q : P) (hq : q ≤ p) : ∃ r ≤ q, goodClass (assigned f) c r i x := by
      obtain ⟨r,hr,j,hj,hx⟩ := h q hq
      exact ⟨r,hr,goodClass_mono (f := assigned f) (c := c) (fun {_ _} h {_ _} h' => Name.forcesMem_mono h h') hj hx⟩
    constructor
    · intro q hq t ht hd C hC
      obtain ⟨r,hr,hg⟩ := dense q hq
      obtain ⟨s,hs,z,hz,he,hf⟩ := hg.1 r le_rfl t ht
        (fun a ha => Name.forcesMem_mono hr (hd a ha)) C hC
      exact ⟨s,hs.trans hr,z,hz,he,hf⟩
    · apply Name.forcesMem_of_dense
      intro q hq
      obtain ⟨r,hr,hg⟩ := dense q hq
      exact ⟨r,hr,hg.2⟩
  · exact fun h => SubsetName.forces_of_tag _ h

/-- Checked members of the union of the named sets are forced on a dense set below p. -/
def ForcesCover (A : Set κ.ord.toType) (X : Λ.ord.toType → Name P) (p : P) : Prop :=
  ∀ q ≤ p, ∀ x ∈ A, ∃ r ≤ q, ∃ i, Name.ForcesMem (check (ordinalValue x)) (X i) r

/-- Lemma 2.3. The names Xᵢ for the cover of a stationary set, for a function name f. -/
theorem exists_cover_names (hκ : κ.IsRegular) (hΛ : ℵ₀ ≤ Λ) (hsmall : Λ < κ)
    (hclosed : ClosedBelow (Order.succ Λ) (univ : Set P))
    (c : PairColoring κ.ord.toType Λ.ord.toType) (f : Name P) (ht : TotalOn f ⊤ κ Λ)
    (hstat : StationaryRestrictions c f) :
    ∃ (p : P) (A : Set κ.ord.toType) (X : Λ.ord.toType → Name P), Stationary A ∧
      ForcesCover A X p ∧ ∀ q ≤ p, ∀ i x y, x ≠ y →
        Name.ForcesMem (check (ordinalValue x)) (X i) q →
        Name.ForcesMem (check (ordinalValue y)) (X i) q → ∀ C, IsClub C →
        ∃ r ≤ q, ∃ z ∈ C, Name.ForcesMem (check (ordinalValue z)) (X i) r ∧
          z ∈ neighbors c i x ∧ z ∈ neighbors c i y := by
  obtain ⟨p,A,hA,hcov,hedge⟩ := internal_stationary_cover hκ hΛ hsmall hclosed c (assigned f)
    (fun {_ _} h {_ _} h' => Name.forcesMem_mono h h') (fun q => ht q le_top) (stationary_of_restrictions hstat)
  refine ⟨p,A,fun i => (goodName c f i).toName ordinalValue,hA,?_,?_⟩
  · intro q hq x hx
    simpa only [goodName_forces] using hcov q hq x hx
  · simpa only [goodName_forces] using hedge

/-- Lemma 2.4 with Uᵢ(q) defined by forcing membership in Xᵢ. -/
theorem descend_cover_names (hκ : κ.IsRegular) (hΛ : ℵ₀ ≤ Λ) (hsmall : Λ < κ)
    (hp : ∀ θ, ℵ₀ ≤ θ → θ < κ → θ ^< Λ < κ) (p₀ : P)
    (hc : ClosedBelow (Order.succ Λ) (univ : Set P)) {A : Set κ.ord.toType} (hA : Stationary A)
    (X : Λ.ord.toType → Name P) (hcover : ForcesCover A X p₀) :
    ∃ p ≤ p₀, ∃ i, ∀ D : Set P, D ⊆ Iic p → #D < κ →
      Stationary {x : κ.ord.toType | ∀ q ∈ D, ∃ r ≤ q, Name.ForcesMem (check (ordinalValue x)) (X i) r} := by
  apply descend_cover_below hκ hΛ hsmall hp p₀ hc _ _ hA
  · intro q hq x hx
    obtain ⟨r,hr,i,hi⟩ := hcover q hq x hx
    exact ⟨i,r,hr,hi⟩
  · exact fun _ _ _ hpq _ ⟨r,hr,h⟩ => ⟨r,hr.trans hpq,h⟩

/-- Lemma 2.5 for a name satisfying totality and the ground restrictions of (2.1). -/
theorem stationaryPattern_of_name (hκ : κ.IsRegular) (hΛ : ℵ₀ ≤ Λ) (hsmall : Λ < κ)
    (hp : ∀ θ, ℵ₀ ≤ θ → θ < κ → θ ^< Λ < κ)
    (hc : ClosedBelow (Order.succ Λ) (univ : Set P)) (c : PairColoring κ.ord.toType Λ.ord.toType)
    (f : Name P) (ht : TotalOn f ⊤ κ Λ) (hstat : StationaryRestrictions c f) :
    ∃ (B : Set κ.ord.toType) (i : Λ.ord.toType), StationaryPattern c i B :=
  stationaryPattern_of_decisions hκ hΛ hsmall hp hc c (assigned f)
    (fun {_ _} h {_ _} h' => Name.forcesMem_mono h h') (fun q => ht q le_top) (stationary_of_restrictions hstat)

end Descent
