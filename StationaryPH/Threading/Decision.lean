import StationaryPH.Threading.Paired
import StationaryPH.Forcing.Names

namespace Threading

open Set Cardinal Extraction
universe u v
variable {κ : Cardinal.{u}} {A : Type v} [AddCommGroup A]
private abbrev K (κ : Cardinal) := κ.ord.toType

/-- A name for the graph of a one-family, with coordinates (a,x) for x < a. -/
abbrev GraphName (κ : Cardinal.{u}) (A : Type v) [AddCommGroup A] :=
  Forcing.SubsetName (Approx (K κ) A) ((a : K κ) × Iio a × A)

def GraphName.Decides (g : GraphName κ A) (p : Approx (K κ) A) (a : K κ) (f : Row a A) : Prop :=
  ∀ x, g.Forces p ⟨a,x,f x⟩

theorem GraphName.decides_mono (g : GraphName κ A) {p q : Approx (K κ) A} (hp : q ≤ p)
    {a f} (hg : g.Decides p a f) : g.Decides q a f := fun x => g.forces_mono hp (hg x)

/-- If a name is forced total below p₀, conditions deciding every row through η are dense below p₀. -/
theorem GraphName.decide_bounded (g : GraphName κ A) (hκ : κ.IsRegular) (hu : ℵ₀ < κ)
    (p₀ : Approx (K κ) A) (η : K κ)
    (total : ∀ p ≤ p₀, ∀ (a : Iic η) (x : Iio a.val), ∃ q ≤ p, ∃ c, g.Forces q ⟨a.val,x,c⟩)
    (p : Approx (K κ) A) (hp : p ≤ p₀) :
    ∃ q ≤ p, ∀ a : Iic η, ∃ f, g.Decides q a.val f := by
  classical
  let J := (a : Iic η) × Iio a.val
  have hJ : #J < κ := by
    let f (j : J) : Iic η × Iic η := (j.1,⟨j.2.val,(show j.2.val < j.1.val from j.2.prop).le.trans j.1.prop⟩)
    have hf : Function.Injective f := by
      rintro ⟨a,x⟩ ⟨b,y⟩ he
      have h : a = b := congrArg Prod.fst he
      subst b
      exact congrArg (Sigma.mk a) (Subtype.ext (congrArg (fun t : Iic η × Iic η => t.2.val) he))
    exact (mk_le_of_injective hf).trans_lt (by simp only [mk_prod,lift_id]; exact mul_lt_of_lt hu.le (mk_Iic_lt hu η) (mk_Iic_lt hu η))
  let D (j : J) : Set (Approx (K κ) A) :=
    {q | (∃ c, g.Forces q ⟨j.1.val,j.2,c⟩) ∨ ∀ r ≤ q, ¬r ≤ p₀}
  have hopen (j : J) : IsLowerSet (D j) := by
    rintro q r h (⟨c,hc⟩ | hn)
    · exact Or.inl ⟨c,g.forces_mono h hc⟩
    · exact Or.inr (fun s hs => hn s (hs.trans h))
  have hdense (j : J) (q : Approx (K κ) A) : ∃ r ≤ q, r ∈ D j := by
    by_cases h : ∃ r ≤ q, r ≤ p₀
    · obtain ⟨r,hr,h₀⟩ := h
      obtain ⟨s,hs,hc⟩ := total r h₀ j.1 j.2
      exact ⟨s,hs.trans hr,Or.inl hc⟩
    · exact ⟨q,le_rfl,Or.inr (fun r hr h₀ => h ⟨r,hr,h₀⟩)⟩
  obtain ⟨q,hq,hD⟩ := Approx.distributive hκ J hJ D hopen hdense p
  refine ⟨q,hq,fun a => ?_⟩
  have h (x : Iio a.val) : ∃ c, g.Forces q ⟨a.val,x,c⟩ :=
    (hD ⟨a,x⟩).resolve_right (fun hn => hn q le_rfl (hq.trans hp))
  exact ⟨fun x => (h x).choose,fun x => (h x).choose_spec⟩

theorem GraphName.decide_through (g : GraphName κ A) (hκ : κ.IsRegular) (hu : ℵ₀ < κ)
    (p₀ : Approx (K κ) A)
    (total : ∀ p ≤ p₀, ∀ (a : K κ) (x : Iio a), ∃ q ≤ p, ∃ c, g.Forces q ⟨a,x,c⟩)
    (p : Approx (K κ) A) (hp : p ≤ p₀) (η : K κ) :
    ∃ q ≤ p, ∀ a : Iic η, ∃ f, g.Decides q a.val f :=
  g.decide_bounded hκ hu p₀ η (fun s hs a => total s hs a.val) p hp

end Threading
