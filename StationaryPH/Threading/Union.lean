import StationaryPH.Threading.Paired

namespace Threading

open Set
universe u v
variable {K : Type u} [LinearOrder K] {A : Type v} [AddCommGroup A]

/-- The union of a family of conditions with unbounded heights. -/
noncomputable def genericTwo (G : Set (Approx K A)) (high : ∀ a, ∃ p ∈ G, a ≤ p.height) : Total K A :=
  fun a b hab => let p := (high b.val).choose
    let hp := (high b.val).choose_spec.2
    p.rows ⟨a.val,hab.le.trans hp⟩ ⟨b.val,hp⟩ hab

theorem genericTwo_restrict {G : Set (Approx K A)} (high : ∀ a, ∃ p ∈ G, a ≤ p.height)
    (hd : DirectedOn (· ≥ ·) G) (p : Approx K A) (hp : p ∈ G) :
    restrictTwo (D := Iic p.height) (subset_univ _) (genericTwo G high) = p.rows := by
  funext a b hab
  let q := (high b.val).choose
  obtain ⟨s,_,hsq,hsp⟩ := hd q (high b.val).choose_spec.1 p hp
  exact (hsq.rows ⟨a.val,hab.le.trans (high b.val).choose_spec.2⟩ ⟨b.val,(high b.val).choose_spec.2⟩ hab).symm.trans (hsp.rows a b hab)

theorem genericTwo_coherent {G : Set (Approx K A)} (high : ∀ a, ∃ p ∈ G, a ≤ p.height)
    (hd : DirectedOn (· ≥ ·) G) : TwoCoherent (genericTwo G high) := by
  intro a b c hab hbc
  obtain ⟨p,hp,hcp⟩ := high c.val
  have he := genericTwo_restrict high hd p hp
  have h := p.coherent ⟨a.val,(hab.trans hbc).le.trans hcp⟩ ⟨b.val,hbc.le.trans hcp⟩ ⟨c.val,hcp⟩ hab hbc
  rw [← he] at h
  exact h

theorem genericTwo_mem_iff {G : Set (Approx K A)} (high : ∀ a, ∃ p ∈ G, a ≤ p.height) (hd : DirectedOn (· ≥ ·) G)
    (hup : IsUpperSet G) (p : Approx K A) : p ∈ G ↔ restrictTwo (D := Iic p.height) (subset_univ _) (genericTwo G high) = p.rows := by
  refine ⟨genericTwo_restrict high hd p,fun h => ?_⟩
  obtain ⟨q,hq,hpq⟩ := high p.height
  apply hup (a := q) _ hq
  refine ⟨hpq,fun a b hab => ?_⟩
  have he := genericTwo_restrict high hd q hq
  rw [← he,← h]
  rfl

/-- Over an unbounded filter, the quotient of `D → R` is the threading forcing of its union. -/
noncomputable def genericQuotientIso {G : Set (Approx K A)} (high : ∀ a, ∃ p ∈ G, a ≤ p.height)
    (hd : DirectedOn (· ≥ ·) G) (hup : IsUpperSet G) :
    Thread (genericTwo G high) ≃o {p : Paired K A // p.condition ∈ G} :=
  (Thread.quotientIso _ (genericTwo_coherent high hd)).trans
    (OrderIso.setCongr _ _ (Set.ext (fun p => (genericTwo_mem_iff high hd hup p.condition).symm)))

/-- The union of an unbounded filter on the threading forcing is a global trivializer. -/
theorem thread_union {Φ : Total K A} {H : Set (Thread Φ)} (high : ∀ a, ∃ t ∈ H, a ≤ t.height)
    (hd : DirectedOn (· ≥ ·) H) : ∃ ψ : One (univ : Set K) A, Trivializes Φ ψ ∧
      ∀ t ∈ H, restrictOne (D := Iic t.height) (subset_univ _) ψ = t.rows := by
  let ψ : One (univ : Set K) A := fun a => (high a.val).choose.rows ⟨a.val,(high a.val).choose_spec.2⟩
  have he (t : Thread Φ) (ht : t ∈ H) : restrictOne (D := Iic t.height) (subset_univ _) ψ = t.rows := by
    funext a
    let s := (high a.val).choose
    obtain ⟨u,_,hus,hut⟩ := hd s (high a.val).choose_spec.1 t ht
    exact (hus.rows ⟨a.val,(high a.val).choose_spec.2⟩).symm.trans (hut.rows a)
  refine ⟨ψ,?_,he⟩
  intro a b hab
  obtain ⟨t,ht,hb⟩ := high b.val
  have h := t.thread ⟨a.val,hab.le.trans hb⟩ ⟨b.val,hb⟩ hab
  rw [← he t ht] at h
  exact h

end Threading
