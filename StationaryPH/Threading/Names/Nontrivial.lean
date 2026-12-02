import StationaryPH.Threading.Names.Forcing
import StationaryPH.Threading.Names.Realization

namespace Threading
open Set Forcing Forcing.SetFormula Extraction.InternalSets Cardinal
universe u
noncomputable section
private abbrev K (κ : Cardinal.{u}) := κ.ord.toType
variable {κ : Cardinal.{u}} [OrderBot (K κ)] {A B : Type u} [AddCommGroup A] [AddCommGroup B] [Nontrivial B]
variable {T : Set (Name (Approx (K κ) A))} {M : Set ZFSet.{u}}

/-- No condition of R forces any set-forcing name to be a total trivializer of
the projection to a nonzero direct summand. -/
theorem not_forces_trivializer (hκ : κ.IsRegular) (hu : ℵ₁ < κ) (π : A →+ B) (σ : B →+ A)
    (hπ : Function.RightInverse σ π) (v : EntryCode (K κ) B) (m : Checked.Ground T M)
    (hC : v.coordinates ∈ M) (hR : v.rows ∈ M) (ρ : α → T) (d s g f : α)
    (hD : (ρ d).1 = check v.coordinates) (hS : (ρ s).1 = check v.rows)
    (hF : (ρ f).1 = (approximationTags π).toName v.two) (p : Approx (K κ) A) :
    ¬ (Holds T (totalRowsF d g) ρ p ∧ Holds T (trivialRowsF s g f) ρ p) := by
  classical
  rintro ⟨ht,he⟩
  let τ : CoefficientName κ A B := niceRestriction (ρ g).1 v.one
  have htotal := v.forced_total m ρ d g hC hD ht
  obtain ⟨q,hq,a,b,hab,f₁,f₂,h₁,h₂,ne⟩ := τ.exists_violation π σ hπ hκ hu p (fun q hq a x => by
    obtain ⟨r,hr,c,hc⟩ := htotal q hq a x
    exact ⟨r,hr,c,(forces_niceRestriction (v := v.one) ⟨a,x,c⟩ r).mpr hc⟩)
  let i : RowPair (K κ) := ⟨(a.val,b.val),hab⟩
  obtain ⟨r,hr,F,hgood⟩ := v.forced_exceptions m ρ s g f hR hS he i q hq
  apply ne
  change rowClass (mapTwo π q.rows a b hab) = rowClass (res hab.le f₂ - f₁)
  apply (rowClass_eq_iff _ _).mpr (F.finite_toSet.subset ?_)
  intro x hn
  by_contra hout
  let z : EntryCode.Violation i F B := ⟨x,hout,f₁ x,f₂ ⟨x.val,x.prop.trans hab⟩,π (q.rows a b hab x),hn⟩
  have hval (e : OneEntry (K κ) B) (h : τ.Forces q e) :
      (check (v.one e)).ForcesMem (ρ g).1 r := Name.forcesMem_mono hr ((forces_niceRestriction _ q).mp h)
  apply hgood z
  refine ⟨?_,hval _ (h₁ x),hval _ (h₂ ⟨x.val,x.prop.trans hab⟩)⟩
  rw [hF]
  let t : TwoEntry (K κ) B := ⟨a.val,b.val,hab,x,π (q.rows a b hab x)⟩
  exact Name.forcesMem_mono hr (((approximationTags π).forces_iff_mem (fun _ _ h => Sum.inr.inj (v.injective h)) t q).mp
    ((approximationTags π).forces_of_tag ⟨b.prop,rfl⟩))

end
end Threading
