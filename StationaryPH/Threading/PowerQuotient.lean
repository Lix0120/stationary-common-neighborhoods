import StationaryPH.Threading.Power

namespace Threading
open Set Cardinal Extraction
universe u v w
variable {K : Type u} [LinearOrder K] {A : Type v} [AddCommGroup A] {J : Type w}
variable {G : Set (Approx K A)} (high : ∀ x, ∃ p ∈ G, x ≤ p.height)
  (hd : DirectedOn (· ≥ ·) G) (hup : IsUpperSet G)

/-- The quotient of common-height tuples over G. -/
abbrev PowerOver (G : Set (Approx K A)) (J : Type w) :=
  {p : ThreadsAtHeight K A J // p.val.1.condition ∈ G}

/-- The coordinate maps from the quotient to the full-support threading product. -/
noncomputable def powerOverEmbedding : PowerOver G J ↪o
    Thread (genericTwo G high) × (J → Thread (genericTwo G high)) := by
  let e := (genericQuotientIso high hd hup).symm
  let fst (p : PowerOver G J) := e ⟨p.val.val.1,p.prop⟩
  let coord (p : PowerOver G J) (j : J) := e ⟨p.val.val.2 j,(p.val.prop j).symm ▸ p.prop⟩
  refine OrderEmbedding.ofMapLEIff (fun p => (fst p,coord p)) (fun p q => ?_)
  change (fst p ≤ fst q ∧ ∀ j, coord p j ≤ coord q j) ↔
    p.val.val.1 ≤ q.val.val.1 ∧ ∀ j, p.val.val.2 j ≤ q.val.val.2 j
  simp only [fst,coord,e.le_iff_le]
  rfl

/-- Every tuple of threads extends to a tuple over a single condition in G.
The heights of the original tuple have a common strict bound below κ. -/
theorem powerOverEmbedding_dense {κ : Cardinal.{u}} {J : Type u} (hκ : κ.IsRegular) (hJ : #J < κ)
    {G : Set (Approx κ.ord.toType A)} (high : ∀ x, ∃ p ∈ G, x ≤ p.height)
    (hd : DirectedOn (· ≥ ·) G) (hup : IsUpperSet G)
    (t : Thread (genericTwo G high) × (J → Thread (genericTwo G high))) :
    ∃ p : PowerOver G J, powerOverEmbedding high hd hup p ≤ t := by
  let Φ := genericTwo G high
  have hΦ := genericTwo_coherent high hd
  obtain ⟨β,hβ⟩ := exists_strict_bound hκ
    (mk_range_le.trans_lt hJ : #(range (fun j => (t.2 j).height)) < κ)
  obtain ⟨γ,hγ⟩ := exists_strict_bound hκ
    (by rw [mk_singleton]; exact one_lt_aleph0.trans_le hκ.aleph0_le : #({t.1.height} : Set _) < κ)
  obtain ⟨s,hs,hη⟩ := high (max β γ)
  have extend (x : Thread Φ) (hx : x.height < s.height) :
      ∃ p : Paired κ.ord.toType A, ∃ he : p.condition = s,
        (genericQuotientIso high hd hup).symm ⟨p,he.symm ▸ hs⟩ ≤ x := by
    obtain ⟨⟨δ,f,hf⟩,he,hle⟩ := Thread.lower_at hΦ (fun _ : ℕ => x) (fun _ _ _ => le_rfl) s.height (fun _ => hx)
    change δ = s.height at he
    subst δ
    have ht : Trivializes s.rows f := (genericTwo_restrict high hd s hs) ▸ hf
    exact ⟨⟨s,f,ht⟩,rfl,hle 0⟩
  obtain ⟨p,hp,hpt⟩ := extend t.1 ((hγ _ (mem_singleton _)).trans_le ((le_max_right _ _).trans hη))
  choose q hq hqt using fun j => extend (t.2 j) ((hβ _ ⟨j,rfl⟩).trans_le ((le_max_left _ _).trans hη))
  exact ⟨⟨⟨(p,q),fun j => (hq j).trans hp.symm⟩,hp.symm ▸ hs⟩,hpt,hqt⟩

end Threading
