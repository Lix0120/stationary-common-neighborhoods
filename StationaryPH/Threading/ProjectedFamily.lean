import StationaryPH.Threading.Summand

namespace Threading

open Set Cardinal
open scoped Cardinal
universe u
variable {κ : Cardinal.{u}} {A B : Type u} [AddCommGroup A] [AddCommGroup B]
private abbrev K (κ : Cardinal) := κ.ord.toType

def CoefficientName.violations (g : CoefficientName κ A B) (π : A →+ B) : Set (Approx (K κ) A) :=
  {q | ∃ (a b : Iic q.height) (hab : a.val < b.val) (f : Row a.val B) (r : Row b.val B),
      g.Reads q a.val f ∧ g.Reads q b.val r ∧ rowClass (mapTwo π q.rows a b hab) ≠ rowClass (res hab.le r) - rowClass f}

theorem CoefficientName.violations_dense [Nontrivial B] (g : CoefficientName κ A B)
    (π : A →+ B) (σ : B →+ A) (hs : Function.RightInverse σ π) (hκ : κ.IsRegular) (hu : ℵ₁ < κ)
    {p₀ : Approx (K κ) A} (total : ∀ p ≤ p₀, ∀ (a : K κ) (x : Iio a), ∃ q ≤ p, ∃ c, g.Forces q ⟨a,x,c⟩) :
    ∀ p ≤ p₀, ∃ q ≤ p, q ∈ g.violations π :=
  fun p hp => g.exists_violation π σ hs hκ hu p (fun r hr => total r (hr.trans hp))

theorem CoefficientName.violations_lower (g : CoefficientName κ A B) (π : A →+ B) : IsLowerSet (g.violations π) := by
  rintro q p h ⟨a,b,hab,f,r,hf,hr,hne⟩
  refine ⟨⟨a.val,a.prop.trans h.height⟩,⟨b.val,b.prop.trans h.height⟩,hab,f,r,
    fun x => g.forces_mono h (hf x),fun x => g.forces_mono h (hr x),?_⟩
  change rowClass (π ∘ p.rows _ _ hab) ≠ _
  rwa [h.rows a b hab]

/-- The projected generic two-family is nontrivial against the value of each candidate name. -/
theorem CoefficientName.not_trivializes_genericTwo (g : CoefficientName κ A B) (π : A →+ B)
    {G : Set (Approx (K κ) A)} (hd : DirectedOn (· ≥ ·) G) (hup : IsUpperSet G) (high : ∀ a, ∃ p ∈ G, a ≤ p.height)
    (hit : (G ∩ g.violations π).Nonempty) (atomic : ∀ z, (G ∩ g.deciders z).Nonempty)
    (ψ : One (univ : Set (K κ)) B)
    (value : ∀ (a : K κ) (x : Iio a) (c : B), (∃ t ∈ G, (⟨a,x,c⟩,t) ∈ g) → ψ ⟨a,trivial⟩ x = c) :
    ¬Trivializes (mapTwo π (genericTwo G high)) ψ := by
  obtain ⟨q,hq,a,b,hab,f,r,hf,hr,hne⟩ := hit
  have read (a : K κ) (f : Row a B) (hf : g.Reads q a f) : ψ ⟨a,trivial⟩ = f := by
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
  apply Eq.trans _ eqn
  exact congrArg (fun z : Two (Iic q.height) A => rowClass (mapTwo π z a b hab)) (genericTwo_restrict high hd q hq).symm

/-- Both projected two-families in Lemma 7.5 have dense sets of violations in the same forcing. -/
theorem projections_nontrivial [Nontrivial A] [Nontrivial B] (hκ : κ.IsRegular) (hu : ℵ₁ < κ)
    (g₀ : CoefficientName κ (A × B) A) (g₁ : CoefficientName κ (A × B) B)
    {p₀ : Approx (K κ) (A × B)}
    (h₀ : ∀ p ≤ p₀, ∀ (a : K κ) (x : Iio a), ∃ q ≤ p, ∃ c, g₀.Forces q ⟨a,x,c⟩)
    (h₁ : ∀ p ≤ p₀, ∀ (a : K κ) (x : Iio a), ∃ q ≤ p, ∃ c, g₁.Forces q ⟨a,x,c⟩) :
    ∀ p ≤ p₀, ∃ q ≤ p, q ∈ g₀.violations (AddMonoidHom.fst A B) ∩ g₁.violations (AddMonoidHom.snd A B) := by
  intro p hp
  obtain ⟨r,hr,h₀'⟩ := g₀.violations_dense (AddMonoidHom.fst A B) (AddMonoidHom.inl A B) (fun _ => rfl) hκ hu h₀ p hp
  obtain ⟨q,hq,h₁'⟩ := g₁.violations_dense (AddMonoidHom.snd A B) (AddMonoidHom.inr A B) (fun _ => rfl) hκ hu h₁ r (hr.trans hp)
  exact ⟨q,hq.trans hr,g₀.violations_lower _ hq h₀',h₁'⟩

end Threading
