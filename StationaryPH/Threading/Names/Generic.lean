import StationaryPH.Threading.Names.Model

namespace Threading
open Set Forcing Forcing.SetFormula Extraction.InternalSets Cardinal FirstOrder
universe u
noncomputable section
private abbrev K (κ : Cardinal.{u}) := κ.ord.toType

def heightSets {K A : Type u} [LinearOrder K] [AddCommGroup A] (w : Approx K A → ZFSet.{u}) :=
  ZFSet.range fun a : K => subsetCode w {p | a ≤ p.height}

theorem generic_heights {K A : Type u} [LinearOrder K] [AddCommGroup A] {M : Set ZFSet.{u}}
    (W : Transitive M) {w : Approx K A → ZFSet.{u}} {G : Set (Approx K A)}
    (gen : GenericOver M w G) (h : heightSets w ∈ M) (a : K) : ∃ p ∈ G, a ≤ p.height := by
  have he : subsetCode w {p | a ≤ p.height} ∈ M := W h (ZFSet.mem_range.mpr ⟨a,rfl⟩)
  obtain ⟨p,hp,hh⟩ := gen.meets _ he (fun s => s.unbounded_heights a)
  exact ⟨p,hp,hh⟩

variable {κ : Cardinal.{u}} [OrderBot (K κ)] {A B : Type u} [AddCommGroup A] [AddCommGroup B]
variable {M : Set ZFSet.{u}} {w : Approx (K κ) A → ZFSet.{u}} {G : Set (Approx (K κ) A)}

/-- For an R-generic G over a transitive ground model, the projected family is
in M[G]. Every one-family in M[G] fails to trivialize the projection. -/
theorem generic_projection [Nontrivial B] (hκ : κ.IsRegular) (hu : ℵ₁ < κ)
    (π : A →+ B) (σ : B →+ A) (hπ : Function.RightInverse σ π)
    (v : EntryCode (K κ) B) (W : ZFCMinus M) (P : PosetIn M w) (hw : Function.Injective w)
    (gen : GenericOver M w G) (height : heightSets w ∈ M) (coords : v.coordinates ∈ M) (rows : v.rows ∈ M)
    (incidence : tagRelation w v.two (approximationTags π) ∈ M) :
    let high := generic_heights W.transitive gen height
    let Φ := mapTwo π (genericTwo G high)
    TwoCoherent Φ ∧ subsetCode v.two (twoGraph Φ) ∈ extension M w G ∧
    ∀ ψ : One (univ : Set (K κ)) B, subsetCode v.one (oneGraph ψ) ∈ extension M w G → ¬ Trivializes Φ ψ := by
  let ht := gen.top_mem P
  let high := generic_heights W.transitive gen height
  let Φ := mapTwo π (genericTwo G high)
  let χ := (approximationTags π).toName v.two
  have hc : χ.code w ∈ M := code_of_tagRelation W w (P.conditions ⊤) v.two _ incidence
  have hv : χ.val G = subsetCode v.two (twoGraph Φ) := val_approximationTags ht high gen.dir π _
  refine ⟨(genericTwo_coherent high gen.dir).map π,⟨χ,hc,hv⟩,?_⟩
  rintro ψ ⟨τ,hτ,valτ⟩ htr
  let ρ : Fin 4 → internalNames M w := ![P.checkInternal W ⟨_,coords⟩,P.checkInternal W ⟨_,rows⟩,⟨τ,hτ⟩,⟨χ,hc⟩]
  let ρ' (i : Fin 4) : extension M w G := ⟨(ρ i).1.val G,(ρ i).1,(ρ i).2,rfl⟩
  have V : Transitive (extension M w G) := fun h => extension_transitive M w G W.transitive h
  have coord : (ρ' 0).1 = v.coordinates := by
    change (check v.coordinates : Name (Approx (K κ) A)).val G = v.coordinates
    exact val_check ht _
  have row : (ρ' 1).1 = v.rows := by
    change (check v.rows : Name (Approx (K κ) A)).val G = v.rows
    exact val_check ht _
  let S := (totalRowsF (0 : Fin 4) 2) ⊓ trivialRowsF 1 2 3
  have H : S.Realize ρ' := (Language.Formula.realize_inf).mpr ⟨v.total_graph V ρ' ψ (d := 0) (g := 2) coord valτ,
    (v.trivial_graph_iff V ρ' ψ Φ (d := 1) (g := 2) (f := 3) row valτ hv).mpr htr⟩
  obtain ⟨p,_,h⟩ := (P.truth_extension W hw gen S ρ' ρ (fun _ => rfl)).mp H
  let m : Checked.Ground (internalNames M w) M := ⟨W.transitive,fun _ hx => W.checkCode_mem w (P.conditions ⊤) hx⟩
  exact not_forces_trivializer hκ hu π σ hπ v m coords rows ρ 0 1 2 3 rfl rfl rfl p ((holds_inf _ _ ρ p).mp h)

end
end Threading
