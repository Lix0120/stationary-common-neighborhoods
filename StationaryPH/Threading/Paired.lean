import StationaryPH.Threading.Projection
import StationaryPH.Descent.Distributive

namespace Threading

open Set Cardinal Extraction
universe u v w
variable {K : Type u} [LinearOrder K] {A : Type v} [AddCommGroup A]

/-- The union of a descending chain of equal-height pairs extends to any upper
bound η of the earlier heights. Outside the union use ψ = 0 and φ = dψ. -/
theorem Paired.lower_at {J : Type w} [LinearOrder J] (t : J → Paired K A) (ht : Antitone t)
    (η : K) (hη : ∀ j, (t j).condition.height ≤ η) : ∃ p : Paired K A, p.condition.height = η ∧ ∀ j, p ≤ t j := by
  classical
  let a (j) := (t j).condition.height
  let ψ (x : Iic η) : Row x.val A := if h : ∃ j, x.val ≤ a j then (t h.choose).rows ⟨x.val,h.choose_spec⟩ else 0
  have hψ (j) (x : Iic η) (hx : x.val ≤ a j) : ψ x = (t j).rows ⟨x.val,hx⟩ := by
    have h : ∃ j, x.val ≤ a j := ⟨j,hx⟩
    rw [show ψ x = _ from dif_pos h]
    rcases le_total h.choose j with h' | h'
    · exact ((ht h').rows ⟨x.val,h.choose_spec⟩).symm
    · exact (ht h').rows ⟨x.val,hx⟩
  let φ : Two (Iic η) A := fun x y hxy => if h : ∃ j, y.val ≤ a j then
    (t h.choose).condition.rows ⟨x.val,hxy.le.trans h.choose_spec⟩ ⟨y.val,h.choose_spec⟩ hxy else res hxy.le (ψ y) - ψ x
  have hφ (j) (x y : Iic η) (hxy : x.val < y.val) (hy : y.val ≤ a j) :
      φ x y hxy = (t j).condition.rows ⟨x.val,hxy.le.trans hy⟩ ⟨y.val,hy⟩ hxy := by
    have h : ∃ j, y.val ≤ a j := ⟨j,hy⟩
    rw [show φ x y hxy = _ from dif_pos h]
    rcases le_total h.choose j with h' | h'
    · exact ((ht h').condition.rows ⟨x.val,hxy.le.trans h.choose_spec⟩ ⟨y.val,h.choose_spec⟩ hxy).symm
    · exact (ht h').condition.rows ⟨x.val,hxy.le.trans hy⟩ ⟨y.val,hy⟩ hxy
  have hthread : Trivializes φ ψ := by
    intro x y hxy
    by_cases h : ∃ j, y.val ≤ a j
    · obtain ⟨j,hj⟩ := h
      rw [hφ j x y hxy hj,hψ j y hj,hψ j x (hxy.le.trans hj)]
      exact (t j).thread _ _ hxy
    · rw [show φ x y hxy = _ from dif_neg h]
      rfl
  refine ⟨⟨⟨η,φ,hthread.coherent⟩,ψ,hthread⟩,rfl,fun j => ?_⟩
  refine ⟨⟨hη j,fun x y hxy => hφ j ⟨x.val,x.prop.trans (hη j)⟩ ⟨y.val,y.prop.trans (hη j)⟩ hxy y.prop⟩,
    fun x => hψ j ⟨x.val,x.prop.trans (hη j)⟩ x.prop⟩

/-- Lemma 7.3, `<κ`-closure of the equal-height suborder. -/
theorem Paired.closedBelow {κ : Cardinal.{u}} (hκ : κ.IsRegular) : ClosedBelow κ (univ : Set (Paired κ.ord.toType A)) := by
  intro δ _ hδ f hf _
  have hs : #(range (fun j => (f j).condition.height)) < κ :=
    mk_range_le.trans_lt (by simpa only [mk_toType] using Cardinal.lt_ord.mp hδ)
  obtain ⟨η,hη⟩ := exists_strict_bound hκ hs
  obtain ⟨p,_,hp⟩ := Paired.lower_at f hf η (fun j => (hη _ ⟨j,rfl⟩).le)
  exact ⟨p,trivial,hp⟩

/-- The forcing adding the two-coherent family is `<κ`-distributive. -/
theorem Approx.distributive {κ : Cardinal.{u}} (hκ : κ.IsRegular) : Descent.Distributive κ (Approx κ.ord.toType A) :=
  Descent.distributive_of_projection Paired.condition Paired.projection_mono Paired.projection_onto
    (fun q p h => by obtain ⟨r,hr,he⟩ := q.projection_lift p h; exact ⟨r,hr,he.le⟩)
    (Descent.distributive_of_closed (Paired.closedBelow hκ))

theorem Approx.unbounded_heights (p : Approx K A) (η : K) : ∃ q ≤ p, η ≤ q.height := by
  obtain ⟨φ,hφ,he⟩ := exists_coherent_extension (le_max_left p.height η) p.rows p.coherent
  let q : Approx K A := ⟨max p.height η,φ,hφ⟩
  refine ⟨q,⟨le_max_left _ _,fun x y hxy => ?_⟩,le_max_right _ _⟩
  exact congrArg (fun f : Two (Iic p.height) A => f x y hxy) he

theorem Paired.unbounded_heights (p : Paired K A) (η : K) : ∃ q ≤ p, η ≤ q.condition.height := by
  obtain ⟨s,hs,hη⟩ := p.condition.unbounded_heights η
  obtain ⟨q,hq,he⟩ := p.projection_lift s hs
  exact ⟨q,hq,he ▸ hη⟩

/-- Equal-height pairs whose first coordinates are restrictions of Φ. -/
def Over (Φ : Total K A) := {p : Paired K A // restrictTwo (D := Iic p.condition.height) (subset_univ _) Φ = p.condition.rows}

instance (Φ : Total K A) : PartialOrder (Over Φ) := inferInstanceAs (PartialOrder (Subtype _))

/-- Equation after (7.1). The quotient over the restrictions of Φ is order-isomorphic to `T(Φ)`. -/
noncomputable def Thread.quotientIso (Φ : Total K A) (hΦ : TwoCoherent Φ) : Thread Φ ≃o Over Φ := by
  let embed (t : Thread Φ) : Over Φ :=
    ⟨⟨⟨t.height,restrictTwo (subset_univ _) Φ,fun a b c hab hbc => hΦ _ _ _ hab hbc⟩,t.rows,t.thread⟩,rfl⟩
  let back (p : Over Φ) : Thread Φ := ⟨p.val.condition.height,p.val.rows,p.prop.symm ▸ p.val.thread⟩
  refine { toFun := embed, invFun := back, left_inv := fun _ => rfl, right_inv := ?_, map_rel_iff' := ?_ }
  · rintro ⟨⟨⟨γ,φ,hφ⟩,ψ,hψ⟩,he⟩
    change restrictTwo (D := Iic γ) (E := univ) (subset_univ _) Φ = φ at he
    subst φ
    rfl
  · intro a b
    constructor
    · intro h
      exact ⟨h.condition.height,h.rows⟩
    · intro h
      exact ⟨⟨h.height,fun _ _ _ => rfl⟩,h.rows⟩

end Threading
