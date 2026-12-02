import StationaryPH.Shioya.Forcing

namespace Shioya
open Set Cardinal Forcing
universe u
noncomputable section

/-- The von Neumann hierarchy. -/
def V (α : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sUnion (ZFSet.range fun i : Shrink.{u} (Iio α) =>
    (V (((equivShrink (Iio α)).symm i).val)).powerset)
termination_by α
decreasing_by exact ((equivShrink (Iio α)).symm i).prop

theorem mem_V (α : Ordinal.{u}) (x : ZFSet.{u}) : x ∈ V α ↔ x.rank < α := by
  induction α using WellFoundedLT.induction generalizing x with
  | ind α ih =>
    rw [V,ZFSet.mem_sUnion]
    constructor
    · rintro ⟨y,hy,hx⟩
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hy
      let β := (equivShrink (Iio α)).symm i
      exact (ZFSet.rank_le_iff.2 (fun z hz => (ih β.val β.prop z).1 (ZFSet.mem_powerset.1 hx hz))).trans_lt β.prop
    · intro h
      let i := equivShrink (Iio α) ⟨x.rank,h⟩
      refine ⟨_,ZFSet.mem_range.2 ⟨i,rfl⟩,ZFSet.mem_powerset.2 ?_⟩
      simp only [i,Equiv.symm_apply_apply]
      exact fun z hz => (ih x.rank h z).2 (ZFSet.rank_lt_of_mem hz)

private instance smallPosets (θ : Ordinal.{u}) :
    Small.{u} {P : PosetCode.{u} // (ZFSet.pair P.carrier P.relation).rank < θ} := by
  let code (P : {P : PosetCode.{u} // (ZFSet.pair P.carrier P.relation).rank < θ}) :
      (V θ).toSet := ⟨ZFSet.pair P.val.carrier P.val.relation,(mem_V _ _).2 P.prop⟩
  apply small_of_injective (f := code)
  rintro ⟨⟨x,r,g,h,t,a⟩,hp⟩ ⟨⟨y,s,g',h',t',a'⟩,hq⟩ eq
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.1 (congrArg Subtype.val eq)
  rfl

/-- W(κ,λ) is set-sized in the universe of its material forcing orders. -/
instance smallCondition (κ : Cardinal.{u}) (θ : Ordinal.{u}) : Small.{u} (Condition κ θ) := by
  let Codes := {P : PosetCode.{u} // (ZFSet.pair P.carrier P.relation).rank < θ}
  let A := Σ P : Codes, Σ γ : Iio θ, P.val.Point × (γ.val.toType → RegularOpen P.val.Point)
  let code (a : Condition κ θ) : A :=
    ⟨⟨a.poset,a.rank_lt⟩,⟨a.length,a.length_lt⟩,a.point,a.bit⟩
  apply small_of_injective (f := code)
  rintro ⟨P,hP,sP,cP,p,γ,hγ,τ⟩ ⟨Q,hQ,sQ,cQ,q,δ,hδ,σ⟩ eq
  obtain rfl : P = Q := congrArg (fun z : A => z.1.val) eq
  obtain rfl : γ = δ := congrArg (fun z : A => z.2.1.val) eq
  have e : Sigma.mk (⟨γ,hγ⟩ : Iio θ) (p,τ) =
      (Sigma.mk (⟨γ,hδ⟩ : Iio θ) (q,σ) : Σ i : Iio θ, P.Point × (i.val.toType → RegularOpen P.Point)) :=
    Sigma.mk.inj_iff.1 eq |>.2 |> eq_of_heq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((Sigma.mk.inj_iff.1 e).2 |> eq_of_heq)
  rfl

/-- A representative of the dual Shioya forcing in Type u. -/
abbrev W (κ : Cardinal.{u}) (θ : Ordinal.{u}) : Type u := Shrink.{u} (Condition κ θ)

def orderW {κ : Cardinal.{u}} (hu : ℵ₀ < κ) (θ : Ordinal.{u}) : Preorder (W κ θ) :=
  letI := Condition.forcingOrder hu θ
  Preorder.lift (equivShrink (Condition κ θ)).symm

end
end Shioya
