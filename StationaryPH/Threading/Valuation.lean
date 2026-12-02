import StationaryPH.Threading.Diagonal
import StationaryPH.Threading.Union

namespace Threading

open Set Cardinal
open scoped Cardinal
universe u v
variable {κ : Cardinal.{u}} {A : Type v} [AddCommGroup A]
private abbrev K (κ : Cardinal) := κ.ord.toType

/-- Conditions deciding a failure of the trivializing equation for a fixed graph name. -/
def GraphName.violations (g : GraphName κ A) : Set (Approx (K κ) A) :=
  {q | ∃ (a b : Iic q.height) (hab : a.val < b.val) (f : Row a.val A) (r : Row b.val A),
    g.Decides q a.val f ∧ g.Decides q b.val r ∧ rowClass (q.rows a b hab) ≠ rowClass (res hab.le r) - rowClass f}

theorem GraphName.violations_lower (g : GraphName κ A) : IsLowerSet g.violations := by
  rintro q p h ⟨a,b,hab,f,r,hf,hr,hne⟩
  refine ⟨⟨a.val,a.prop.trans h.height⟩,⟨b.val,b.prop.trans h.height⟩,hab,f,r,g.decides_mono h hf,g.decides_mono h hr,?_⟩
  rwa [h.rows a b hab]

theorem GraphName.violations_dense [Nontrivial A] (g : GraphName κ A) (hκ : κ.IsRegular) (hu : ℵ₁ < κ)
    {p₀ : Approx (K κ) A} (total : ∀ p ≤ p₀, ∀ (a : K κ) (x : Iio a), ∃ q ≤ p, ∃ c, g.Forces q ⟨a,x,c⟩) :
    ∀ p ≤ p₀, ∃ q ≤ p, q ∈ g.violations :=
  fun p hp => g.exists_violation hκ hu p (fun s hs => total s (hs.trans hp))

/-- The value of the graph name fails to trivialize the union of a generic filter meeting
the dense set of violations and the atomic deciders for the graph. -/
theorem GraphName.not_trivializes_genericTwo (g : GraphName κ A) {G : Set (Approx (K κ) A)}
    (hd : DirectedOn (· ≥ ·) G) (hup : IsUpperSet G) (high : ∀ a, ∃ p ∈ G, a ≤ p.height)
    (hit : (G ∩ g.violations).Nonempty) (atomic : ∀ z, (G ∩ g.deciders z).Nonempty)
    (ψ : One (univ : Set (K κ)) A)
    (value : ∀ (a : K κ) (x : Iio a) (c : A), (∃ t ∈ G, (⟨a,x,c⟩,t) ∈ g) → ψ ⟨a,trivial⟩ x = c) :
    ¬Trivializes (genericTwo G high) ψ := by
  obtain ⟨q,hq,a,b,hab,f,r,hf,hr,hne⟩ := hit
  have read (a : K κ) (f : Row a A) (hf : g.Decides q a f) : ψ ⟨a,trivial⟩ = f := by
    funext x
    apply value
    obtain ⟨t,ht,hyes | hno⟩ := atomic ⟨a,x,f x⟩
    · obtain ⟨s,hs,he⟩ := hyes
      exact ⟨s,hup hs ht,he⟩
    · obtain ⟨s,_,hsq,hst⟩ := hd q hq t ht
      obtain ⟨k,hk,j,hj,he⟩ := hf x s hsq
      exact (hno k (hk.trans hst) j hj he).elim
  intro h
  apply hne
  have eqn := h (⟨a.val,trivial⟩ : (univ : Set (K κ))) ⟨b.val,trivial⟩ hab
  rw [read a.val f hf,read b.val r hr] at eqn
  exact (congrArg rowClass (congrArg (fun z : Two (Iic q.height) A => z a b hab) (genericTwo_restrict high hd q hq))).symm.trans eqn

end Threading
