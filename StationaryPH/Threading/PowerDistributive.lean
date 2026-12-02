import StationaryPH.Threading.OneProjection
import StationaryPH.Descent.DenseEmbedding

namespace Threading
open Set Cardinal Extraction
universe u v w
variable {κ : Cardinal.{u}} {A : Type v} [AddCommGroup A] {J : Type w}

private theorem closedWithTrivializer (hκ : κ.IsRegular) :
    ClosedBelow κ (univ : Set (OneWithTrivializer κ.ord.toType A)) := by
  intro δ _ hδ t ht _
  obtain ⟨η,hη⟩ := exists_strict_bound hκ
    (mk_range_le.trans_lt ((by simpa only [mk_toType] using Cardinal.lt_ord.mp hδ) : #δ.toType < κ) :
      #(range (fun i => (t i).condition.height)) < κ)
  obtain ⟨p,_,hp⟩ := OneWithTrivializer.lower_at t ht η (fun i => (hη _ ⟨i,rfl⟩).le)
  exact ⟨p,trivial,hp⟩

/-- The right-hand product in (8.1) is <κ-distributive with full support. -/
theorem differenceProduct_distributive (hκ : κ.IsRegular) :
    Descent.Distributive κ (Paired κ.ord.toType A × (J → OneApprox κ.ord.toType A)) := by
  let K := κ.ord.toType
  let Q := Paired K A × (J → OneWithTrivializer K A)
  let π (q : Q) := (q.1,fun j => (q.2 j).condition)
  have hc : ClosedBelow κ (univ : Set Q) := by
    intro δ hδ hlt t ht _
    obtain ⟨p,_,hp⟩ := Paired.closedBelow hκ δ hδ hlt (fun i => (t i).1)
      (fun _ _ h => (ht h).1) (fun _ => trivial)
    have co (j : J) := closedWithTrivializer (A := A) hκ δ hδ hlt (fun i => (t i).2 j)
      (fun _ _ h => (ht h).2 j) (fun _ => trivial)
    choose f _ hf using co
    exact ⟨(p,f),trivial,fun i => ⟨hp i,fun j => hf j i⟩⟩
  apply Descent.distributive_of_projection π _ _ _ (Descent.distributive_of_closed hc)
  · exact fun _ _ h => ⟨h.1,fun j => (h.2 j).condition⟩
  · intro p
    choose f he using fun j => OneWithTrivializer.onto (p.2 j)
    exact ⟨(p.1,f),Prod.ext rfl (funext he)⟩
  · intro q p hp
    choose f hl he using fun j => OneWithTrivializer.lift (q.2 j) (p.2 j) (hp.2 j)
    exact ⟨(p.1,f),⟨hp.1,hl⟩,le_rfl,fun j => (he j).le⟩

/-- The equal-height suborder of the iteration in (8.1) is <κ-distributive. -/
theorem threadsAtHeight_distributive {J : Type u} (hκ : κ.IsRegular) (hJ : #J < κ) :
    Descent.Distributive κ (ThreadsAtHeight κ.ord.toType A J) := by
  let e : ThreadsAtHeight κ.ord.toType A J ↪o Paired κ.ord.toType A × (J → OneApprox κ.ord.toType A) :=
    threadPowerIso.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  apply (Descent.distributive_iff_of_dense_embedding e ?_).2 (differenceProduct_distributive hκ)
  intro p
  obtain ⟨q,hq⟩ := differencesAtHeight_dense hκ hJ p
  exact ⟨threadPowerIso.symm q,by simpa [e] using hq⟩

end Threading
