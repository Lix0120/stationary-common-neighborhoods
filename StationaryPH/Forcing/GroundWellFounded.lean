import StationaryPH.Forcing.GroundUltrapower
import StationaryPH.Forcing.InternalWellFounded
import StationaryPH.Forcing.SequenceClosure

namespace Forcing.SetFormula.GroundUltrapower
open Set Cardinal Filter FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {m : ZFSet.{u}} {κ : Cardinal.{u}}
variable (M : ZFCMinus m.toSet) (hk : kappaSet κ ∈ m.toSet) (U : NormalMUltrafilter m.toSet (vertex κ))

private def rowF {α : Type} (x s path k : α) (v : ZFCMinus V) : Fml α :=
  exSets fun j n => (insertOperation v).formula n (j x) (j x) ⊓ exSets fun l b =>
    isValue b (l (j path)) (l n) ⊓ exSets fun t c =>
      isValue c (t (l (j path))) (t (l (j x))) ⊓ comparisonF (t b) c (t (l (j k))) (t (l (j s)))

private theorem realize_rowF {α : Type} (v : ZFCMinus V) (ρ : α → V) (x s path k : α)
    (hK : (ρ k).1 = ZFSet.range (vertex κ)) :
    (rowF x s path k v).Realize ρ ↔ (ρ s).1 = subsetCode (vertex κ) (comparison
      (valueAt (ρ path).1 (insert (ρ x).1 (ρ x).1)) (valueAt (ρ path).1 (ρ x).1)) := by
  simp only [rowF,realize_exSets,Language.Formula.realize_inf,(insertOperation v).realize,realize_isValue v.transitive,
    extend,Sum.elim_inl,Sum.elim_inr]
  have hh (n b c : V) := realize_comparisonF v (extend (extend (extend ρ n) b) c) (.inl (.inr ())) (.inr ())
    (.inl (.inl (.inl k))) (.inl (.inl (.inl s))) hK
  constructor
  · rintro ⟨n,hn,b,hb,c,hc,h⟩
    have he := (hh n b c).1 h
    change (ρ s).1 = subsetCode _ (comparison b.1 c.1) at he
    rwa [hb,hc,hn] at he
  · intro h
    let n : V := ⟨_,v.insert_mem (ρ x).2 (ρ x).2⟩
    let b : V := ⟨_,valueAt_mem_model v.separationReplacement (ρ path).2 n.2⟩
    let c : V := ⟨_,valueAt_mem_model v.separationReplacement (ρ path).2 (ρ x).2⟩
    exact ⟨n,rfl,b,rfl,c,rfl,(hh n b c).2 h⟩

/-- The ground sequence of comparison sets for a material descending sequence of representatives. -/
private theorem rows_mem (v : ZFCMinus V) (hm : m ∈ V) (uV : UltrafilterIn V U)
    (f : ℕ → m.toSet) (hpath : graph natCode (fun n => (f n).1) ∈ V)
    (desc : ∀ n, U.rel (rep M hk (f (n+1))) (rep M hk (f n))) :
    graph natCode (fun n => subsetCode (vertex κ) (comparison (f (n+1)).1 (f n).1)) ∈ V := by
  obtain ⟨u,hu,hU⟩ := uV
  let k : V := ⟨ZFSet.range (vertex κ),v.transitive hm ((range_eq_subsetCode _).symm ▸ hk)⟩
  let F := graph natCode (fun n => (f n).1)
  let A (n : ℕ) := subsetCode (vertex κ) (comparison (f (n+1)).1 (f n).1)
  have hA (n : ℕ) : A n ∈ u := (hU _ (comparison_mem M hk _ _)).2 (desc n)
  let params : Bool → V := Bool.rec k ⟨F,hpath⟩
  let φ : Fml (Unit ⊕ (Unit ⊕ Bool)) := rowF (.inl ()) (.inr (.inl ())) (.inr (.inr true)) (.inr (.inr false)) v
  obtain ⟨L,sub,rel⟩ := InternalDescent.separatePairs v ⟨ZFSet.omega,v.infinity⟩ ⟨u,hu⟩ φ params
  have natmem (n : ℕ) : natCode.{u} n ∈ ZFSet.omega := by rw [← range_natCode_omega]; exact ZFSet.mem_range.2 ⟨n,rfl⟩
  have row (n : ℕ) (z : ZFSet.{u}) (hz : z ∈ u) : ZFSet.pair (natCode n) z ∈ L.1 ↔ z = A n := by
    let x : V := ⟨natCode n,v.transitive v.infinity (natmem n)⟩
    let y : V := ⟨z,v.transitive hu hz⟩
    apply (rel x y (natmem n) hz).trans
    have he := realize_rowF v (relationEnv x y params) (.inl ()) (.inr (.inl ())) (.inr (.inr true)) (.inr (.inr false))
      (show k.1 = ZFSet.range (vertex κ) from rfl)
    change φ.Realize (relationEnv x y params) ↔ _
    apply he.trans
    change (z = subsetCode _ (comparison (valueAt F (insert (natCode n) (natCode n))) (valueAt F (natCode n)))) ↔ _
    have ev (j : ℕ) : valueAt F (natCode j) = (f j).1 :=
      valueAt_graph (v := natCode.{u}) (f := fun i => (f i).1) Coding.natCode_injective j
    rw [← Coding.natCode_succ,ev,ev]
  have eq : L.1 = graph natCode A := by
    apply ZFSet.ext; intro z; rw [graph,ZFSet.mem_range]
    constructor
    · intro h; obtain ⟨x,hx,y,hy,rfl⟩ := ZFSet.mem_prod.1 (sub h)
      obtain ⟨n,rfl⟩ := ZFSet.mem_range.1 (show x ∈ ZFSet.range natCode.{u} from by rw [range_natCode_omega]; exact hx)
      exact ⟨n,congrArg _ ((row n y hy).1 h).symm⟩
    · rintro ⟨n,rfl⟩; exact (row n _ (hA n)).2 rfl
  exact eq ▸ L.2

include M hk in
/-- Countable closure inside V and internal κ-completeness suffice for external well-foundedness of the material ultrapower. -/
theorem wellFounded (v : ZFCMinus V) (hm : m ∈ V) (uV : UltrafilterIn V U) (hu : ℵ₀ < κ)
    (cl : ClosedSequencesIn V m.toSet ℵ₁)
    (complete : ∀ δ : Ordinal.{u}, δ < κ.ord → ∀ A : δ.toType → Set κ.ord.toType,
      graph ordinalValue (fun i => subsetCode (vertex κ) (A i)) ∈ m.toSet →
      (∀ i, A i ∈ U.filter) → (⋂ i, A i) ∈ U.filter) : WellFounded U.rel := by
  obtain ⟨R,hR⟩ := relation_mem M hk U v hm uV
  have wf := v.wellFounded_of_no_internal_descent ⟨m,hm⟩ R (by
    intro f hf desc
    have hr (n : ℕ) := (hR _ _).1 (desc n)
    let A (n : ℕ) : Set κ.ord.toType := comparison (f (n+1)).1 (f n).1
    let S (n : ℕ) := subsetCode (vertex κ) (A n)
    have hs : graph natCode S ∈ V := rows_mem M hk U v hm uV f hf hr
    letI : WellFoundedLT (ULift.{u} ℕ) := ⟨InvImage.wf ULift.down Nat.lt_wfRel.wf⟩
    let δ := Ordinal.type ((· < ·) : ULift.{u} ℕ → _ → Prop)
    let e : δ.toType ≃o ULift.{u} ℕ := OrderIso.ofRelIsoLT (Classical.choice (Ordinal.type_eq.mp (Ordinal.type_toType δ)))
    have hδ {μ : Cardinal.{u}} (hμ : ℵ₀ < μ) : δ < μ.ord := lt_ord.2 (by simpa [δ,Ordinal.card_type] using hμ)
    have hval (i : δ.toType) : ordinalValue i = natCode (e i).down := (ordinalValue_orderIso e i).symm.trans (ordinalValue_nat _)
    have eq : graph ordinalValue (fun i : δ.toType => S (e i).down) = graph natCode S := by
      apply ZFSet.ext; intro z; rw [graph,graph,ZFSet.mem_range,ZFSet.mem_range]
      exact ⟨fun ⟨i,he⟩ => ⟨(e i).down,by simpa only [hval] using he⟩,
        fun ⟨n,he⟩ => ⟨e.symm (ULift.up n),by simpa only [hval,e.apply_symm_apply] using he⟩⟩
    have hc := cl δ (hδ aleph0_lt_aleph_one) (fun i => S (e i).down) (fun i => comparison_mem M hk _ _) (eq.symm ▸ hs)
    have H := complete δ (hδ hu) (fun i => A (e i).down) hc (fun i => hr _)
    letI := U.proper
    obtain ⟨x,hx⟩ := Filter.nonempty_of_mem H
    have chain (n : ℕ) : valueAt (f (n+1)).1 (vertex κ x) ∈ valueAt (f n).1 (vertex κ x) := by
      simpa only [e.apply_symm_apply] using mem_iInter.1 hx (e.symm (ULift.up n))
    exact (WellFounded.wellFounded_iff_no_descending_seq.1 ZFSet.mem_wf).elim
      ⟨fun n => valueAt (f n).1 (vertex κ x),chain⟩)
  let f (z : InternalFunction m.toSet (vertex κ)) : m.toSet := ⟨graph (vertex κ) z.1,z.2⟩
  have he (z) : rep M hk (f z) = z := Subtype.ext (funext (fun i => valueAt_graph ordinalValue_injective i))
  refine Subrelation.wf ?_ (InvImage.wf f wf)
  intro a b hab; apply (hR _ _).2; rwa [he,he]

end
end Forcing.SetFormula.GroundUltrapower
