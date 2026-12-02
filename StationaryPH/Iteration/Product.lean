import StationaryPH.Iteration.Names

namespace Threading

open Set Cardinal Extraction
universe u
variable {κ : Cardinal.{u}} {A J : Type u} [AddCommGroup A]
private abbrev K (κ : Cardinal) := κ.ord.toType
private abbrev R (κ : Cardinal.{u}) (A : Type u) [AddCommGroup A] := Approx (K κ) A

/-- The two-step forcing R * T(Φ)^J, with nice names for heights and rows. -/
structure Iteration {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hu : ℵ₀ < κ) (A J : Type u) [AddCommGroup A] where
  first : R κ A
  name : J → ThreadName κ A
  valid : ∀ j, (name j).Valid first

namespace Iteration
variable {hκ : κ.IsRegular} {hu : ℵ₀ < κ}

structure Extends (p q : Iteration hκ hu A J) : Prop where
  first : p.first ≤ q.first
  names : ∀ s ≤ p.first, ∀ j t r, (p.name j).Reads s t → (q.name j).Reads s r → t ≤ r

instance : Preorder (Iteration hκ hu A J) where
  le := Extends
  le_refl p := ⟨le_rfl,fun s hs j t r ht hr => ((p.valid j).unique s hs t r ht hr).le⟩
  le_trans p q r hp hq := by
    refine ⟨hp.first.trans hq.first,fun s hs j t u ht hu' => ?_⟩
    obtain ⟨s',hs',v,hv⟩ := (q.valid j).decide hκ hu s (hs.trans hp.first)
    exact (hp.names s' (hs'.trans hs) j t v (ThreadName.reads_mono hs' ht) hv).trans
      (hq.names s' ((hs'.trans hs).trans hp.first) j v u hv (ThreadName.reads_mono hs' hu'))

/-- A single condition deciding all the bounded conditions named in the full-support power. -/
theorem decide_tuple (p : Iteration hκ hu A J) (hJ : #J < κ) :
    ∃ q ≤ p.first, ∃ t : J → BoundedOne (K κ) A, ∀ j, (p.name j).Reads q (t j) := by
  classical
  let D (j : J) : Set (R κ A) := {q | (∃ t, (p.name j).Reads q t) ∨ ∀ s ≤ q, ¬s ≤ p.first}
  have lower (j : J) : IsLowerSet (D j) := by
    rintro s t hs (⟨u,h⟩ | h)
    · exact Or.inl ⟨u,ThreadName.reads_mono hs h⟩
    · exact Or.inr (fun r hr => h r (hr.trans hs))
  have dense (j : J) (q : R κ A) : ∃ s ≤ q, s ∈ D j := by
    by_cases h : ∃ s ≤ q, s ≤ p.first
    · obtain ⟨s,hs,h₀⟩ := h
      obtain ⟨r,hr,ht⟩ := (p.valid j).decide hκ hu s h₀
      exact ⟨r,hr.trans hs,Or.inl ht⟩
    · exact ⟨q,le_rfl,Or.inr (fun s hs hq => h ⟨s,hs,hq⟩)⟩
  obtain ⟨q,hq,hD⟩ := Approx.distributive hκ J hJ D lower dense p.first
  have h (j : J) := (hD j).resolve_right (fun hn => hn q le_rfl hq)
  exact ⟨q,hq,fun j => (h j).choose,fun j => (h j).choose_spec⟩

end Iteration

/-- A ground equal-height tuple consists of one first-coordinate condition and J trivializers of it. -/
abbrev GroundTuple (K A J : Type u) [LinearOrder K] [AddCommGroup A] :=
  {d : Approx K A × (J → Paired K A) // ∀ j, (d.2 j).condition = d.1}

def Paired.boundedOne {K : Type u} [LinearOrder K] (d : Paired K A) : BoundedOne K A :=
  ⟨d.condition.height,d.rows⟩

namespace GroundTuple
variable (hκ : κ.IsRegular) (hu : ℵ₀ < κ)

/-- The equal-height tuples with ground second coordinates form a suborder of the two-step forcing. -/
def toIteration : GroundTuple (K κ) A J ↪o Iteration hκ hu A J := by
  let f (d : GroundTuple (K κ) A J) : Iteration hκ hu A J :=
    ⟨d.val.1,fun j => ThreadName.check (d.val.2 j).boundedOne,fun j => d.prop j ▸ ThreadName.check_valid _⟩
  apply OrderEmbedding.ofMapLEIff f
  intro d e
  constructor
  · intro he
    refine ⟨he.first,fun j => ?_⟩
    have hr := he.names d.val.1 le_rfl j (d.val.2 j).boundedOne (e.val.2 j).boundedOne
      ((ThreadName.reads_check _ _ _).mpr rfl) ((ThreadName.reads_check _ _ _).mpr rfl)
    have h₀ : (d.val.2 j).condition ≤ (e.val.2 j).condition := by rw [d.prop,e.prop]; exact he.first
    exact ⟨h₀,hr.choose_spec⟩
  · intro he
    refine ⟨he.1,fun s _ j t r ht hr => ?_⟩
    obtain rfl := (ThreadName.reads_check _ _ _).mp ht
    obtain rfl := (ThreadName.reads_check _ _ _).mp hr
    exact ⟨(he.2 j).condition.height,(he.2 j).rows⟩

/-- The equal-height tuples are dense in the iteration with named coordinates. -/
theorem dense (hJ : #J < κ) (x : Iteration hκ hu A J) :
    ∃ d : GroundTuple (K κ) A J, toIteration hκ hu d ≤ x := by
  obtain ⟨q,hq,t,ht⟩ := x.decide_tuple hJ
  obtain ⟨b,hb⟩ := exists_strict_bound hκ ((mk_range_le (f := fun j => (t j).height)).trans_lt hJ)
  obtain ⟨s,hs,hb'⟩ := q.unbounded_heights b
  have high (j : J) : (t j).height ≤ s.height := ((hb _ ⟨j,rfl⟩).le).trans hb'
  have read (j : J) := ThreadName.reads_mono hs (ht j)
  have pair (j : J) : ∃ d : Paired (K κ) A, d.condition = s ∧ d.boundedOne ≤ t j := by
    let c : Approx (K κ) A := ⟨(t j).height,restrictTwo (Iic_subset_Iic.mpr (high j)) s.rows,
      fun _ _ _ hab hbc => s.coherent _ _ _ hab hbc⟩
    let d : Paired (K κ) A := ⟨c,(t j).rows,(x.valid j).thread s (hs.trans hq) (t j) (read j) (high j)⟩
    have hsc : s ≤ d.condition := ⟨high j,fun _ _ _ => rfl⟩
    obtain ⟨v,hv,he⟩ := d.projection_lift s hsc
    exact ⟨v,he,hv.condition.height,hv.rows⟩
  choose d he hd using pair
  let z : GroundTuple (K κ) A J := ⟨(s,d),he⟩
  refine ⟨z,hs.trans hq,fun r hr j v w hv hw => ?_⟩
  obtain rfl := (ThreadName.reads_check _ _ _).mp hv
  obtain rfl := (x.valid j).unique r ((hr.trans hs).trans hq) w (t j) hw (ThreadName.reads_mono hr (read j))
  exact hd j

end GroundTuple
end Threading
