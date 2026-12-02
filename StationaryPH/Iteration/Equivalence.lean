import StationaryPH.Iteration.Product
import StationaryPH.Threading.PowerDistributive
import StationaryPH.Collapse.Comparison

namespace Threading

open Set Cardinal
universe u
variable {K A J : Type u} [LinearOrder K] [AddCommGroup A]

/-- A singleton tuple of equal-height pairs is a pair. -/
def Paired.singletonIso : Paired K A ≃o GroundTuple K A PUnit.{u+1} where
  toFun d := ⟨(d.condition,fun _ => d),fun _ => rfl⟩
  invFun z := z.val.2 PUnit.unit
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext (z.prop _) (funext (by rintro ⟨⟩; rfl)))
  map_rel_iff' := ⟨fun h => h.2 PUnit.unit,fun h => ⟨h.condition,fun _ => h⟩⟩

/-- Separating the distinguished coordinate identifies the two equal-height presentations in §8. -/
def threadsAtHeightIso : ThreadsAtHeight K A J ≃o GroundTuple K A (Option J) where
  toFun z := ⟨(z.val.1.condition,fun j => j.elim z.val.1 z.val.2),by rintro (_ | j); exacts [rfl,z.prop j]⟩
  invFun z := ⟨(z.val.2 none,fun j => z.val.2 (some j)),fun j => (z.prop (some j)).trans (z.prop none).symm⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext (z.prop none) (funext (by rintro (_ | j) <;> rfl)))
  map_rel_iff' := by
    intro p q
    constructor
    · intro h
      exact ⟨h.2 none,fun j => h.2 (some j)⟩
    · intro h
      exact ⟨h.1.condition,by rintro (_ | j); exacts [h.1,h.2 j]⟩

variable {κ μ : Cardinal.{u}} (hκ : κ.IsRegular) (hu : ℵ₀ < κ)
private abbrev K' (κ : Cardinal) := κ.ord.toType

/-- The embedding of D in R * T(Φ) by constant second-coordinate names. -/
def Paired.inIteration : Paired (K' κ) A ↪o Iteration hκ hu A PUnit.{u+1} :=
  Paired.singletonIso.toOrderEmbedding.trans (GroundTuple.toIteration hκ hu)

theorem Paired.inIteration_dense (p : Iteration hκ hu A PUnit.{u+1}) :
    ∃ d, Paired.inIteration hκ hu d ≤ p := by
  obtain ⟨d,hd⟩ := GroundTuple.dense hκ hu (by simpa only [mk_punit] using one_lt_aleph0.trans hu) p
  exact ⟨Paired.singletonIso.symm d,by simpa [Paired.inIteration] using hd⟩

/-- The ground equal-height suborder is dense on the left of (8.1). -/
theorem threadsAtHeight_iteration_dense (hJ : #J < κ) (p : Iteration hκ hu A (Option J)) :
    ∃ d : ThreadsAtHeight (K' κ) A J, GroundTuple.toIteration hκ hu (threadsAtHeightIso d) ≤ p := by
  have h : #(Option J) < κ := by rw [mk_option]; exact add_lt_of_lt hu.le hJ (one_lt_aleph0.trans hu)
  obtain ⟨z,hz⟩ := GroundTuple.dense hκ hu h p
  exact ⟨threadsAtHeightIso.symm z,by simpa using hz⟩

/-- Equation (8.1) as an order isomorphism between dense suborders of the two forcings. -/
theorem iteration_power_equivalence (hJ : #J < κ) :
    ∃ (E : Set (Iteration hκ hu A (Option J))) (F : Set (Paired (K' κ) A × (J → OneApprox (K' κ) A))),
      (∀ p, ∃ q ∈ E, q ≤ p) ∧ (∀ p, ∃ q ∈ F, q ≤ p) ∧ Nonempty (E ≃o F) := by
  let e := (threadsAtHeightIso (K := K' κ) (A := A) (J := J)).toOrderEmbedding.trans (GroundTuple.toIteration hκ hu)
  let f := OrderEmbedding.subtype {z : Paired (K' κ) A × (J → OneApprox (K' κ) A) | ∀ j, (z.2 j).height = z.1.condition.height}
  refine ⟨range e,range f,fun p => ?_,fun p => ?_,⟨(OrderEmbedding.orderIso (f := e)).symm.trans
    (threadPowerIso.trans (OrderEmbedding.orderIso (f := f)))⟩⟩
  · obtain ⟨d,hd⟩ := threadsAtHeight_iteration_dense hκ hu hJ p
    exact ⟨e d,⟨d,rfl⟩,hd⟩
  · obtain ⟨d,hd⟩ := differencesAtHeight_dense hκ hJ p
    exact ⟨f d,⟨d,rfl⟩,hd⟩

/-- Proposition 8.1, distributivity of the full two-step forcing. -/
theorem iteration_power_distributive (hJ : #J < κ) : Descent.Distributive κ (Iteration hκ hu A (Option J)) := by
  let e := (threadsAtHeightIso (K := K' κ) (A := A) (J := J)).toOrderEmbedding.trans (GroundTuple.toIteration hκ hu)
  apply (Descent.distributive_iff_of_dense_embedding e _).1 (threadsAtHeight_distributive hκ hJ)
  exact threadsAtHeight_iteration_dense hκ hu hJ

/-- Equation (7.1) for the two-step forcing and the partial-function collapse. -/
theorem iteration_collapse_equivalence (hμ : μ.IsRegular) (hm : μ ≤ κ) (hp : κ ^< κ ≤ κ) (hA : #A ≤ κ) :
    ∃ (E : Set (Iteration hκ hu A PUnit.{u+1} × Collapse.Condition μ (K' κ))) (F : Set (Collapse.Condition μ (K' κ))),
      (∀ p, ∃ q ∈ E, q ≤ p) ∧ (∀ p, ∃ q ∈ F, q ≤ p) ∧ Nonempty (E ≃o F) := by
  let C := Collapse.Condition μ (K' κ)
  let e : Paired (K' κ) A × C ↪o Iteration hκ hu A PUnit.{u+1} × C :=
    OrderEmbedding.ofMapLEIff (fun p => (Paired.inIteration hκ hu p.1,p.2)) (fun _ _ => and_congr (Paired.inIteration hκ hu).le_iff_le Iff.rfl)
  obtain ⟨D,F,hD,hF,⟨b⟩⟩ := Collapse.paired_collapse_equivalence hμ hκ hm hu hp hA
  let eD := (OrderEmbedding.subtype D).trans e
  refine ⟨range eD,F,fun p => ?_,hF,⟨(OrderEmbedding.orderIso (f := eD)).symm.trans b⟩⟩
  obtain ⟨d,hd⟩ := Paired.inIteration_dense hκ hu p.1
  obtain ⟨z,hz,hl⟩ := hD (d,p.2)
  exact ⟨e z,⟨⟨z,hz⟩,rfl⟩,(e.monotone hl).trans ⟨hd,le_rfl⟩⟩

end Threading
