import StationaryPH.Iteration.PowerProjection
import StationaryPH.Threading.PowerQuotient

namespace Threading
open Set Cardinal
universe u
noncomputable section
variable {κ : Cardinal.{u}} {A I J : Type u} [AddCommGroup A]
private abbrev K (κ : Cardinal.{u}) := κ.ord.toType

def Iteration.reindex {hr : κ.IsRegular} {hu : ℵ₀ < κ} (e : I ≃ J) : Iteration hr hu A I ≃o Iteration hr hu A J where
  toFun p := ⟨p.first,p.name ∘ e.symm,fun i => p.valid _⟩
  invFun p := ⟨p.first,p.name ∘ e,fun i => p.valid _⟩
  left_inv p := by cases p; simp [Function.comp_assoc]
  right_inv p := by cases p; simp [Function.comp_assoc]
  map_rel_iff' := ⟨fun h => ⟨h.first,fun s hs i t r ht hr => h.names s hs (e i) t r (by simpa using ht) (by simpa using hr)⟩,
    fun h => ⟨h.first,fun s hs i t r ht hr => h.names s hs (e.symm i) t r ht hr⟩⟩

abbrev OtherCoordinates {η : Ordinal.{u}} (pos : η ≠ 0) := {i : η.toType // i ≠ ordinalPowerZero pos}

theorem otherCoordinates_small {η : Ordinal.{u}} (pos : η ≠ 0) (hη : η < κ.ord) :
    #(OtherCoordinates pos) < κ := (mk_subtype_le _).trans_lt ((mk_toType η).trans_lt ((lt_ord).1 hη))

/-- Equation (8.1) with the full-support product indexed by the ordinal η. -/
theorem ordinal_iteration_equivalence (hr : κ.IsRegular) (hu : ℵ₀ < κ) {η : Ordinal.{u}} (pos : η ≠ 0) (hη : η < κ.ord) :
    ∃ (E : Set (Iteration hr hu A η.toType)) (F : Set (Paired (K κ) A × (OtherCoordinates pos → OneApprox (K κ) A))),
      (∀ p, ∃ q ∈ E, q ≤ p) ∧ (∀ p, ∃ q ∈ F, q ≤ p) ∧ Nonempty (E ≃o F) := by
  let e := Iteration.reindex (A := A) (hr := hr) (hu := hu) (ordinalPowerIndex pos)
  obtain ⟨E,F,d,f,⟨is⟩⟩ := iteration_power_equivalence (A := A) hr hu (otherCoordinates_small pos hη)
  let embed := (OrderEmbedding.subtype E).trans e.toOrderEmbedding
  refine ⟨Set.range embed,F,?_,f,⟨(OrderEmbedding.orderIso (f := embed)).symm.trans is⟩⟩
  intro p
  obtain ⟨q,hq,le⟩ := d (e.symm p)
  exact ⟨embed ⟨q,hq⟩,⟨⟨q,hq⟩,rfl⟩,(e.le_symm_apply).1 le⟩

/-- Separating coordinate zero in a full-support product. -/
def ordinalPowerIso {η : Ordinal.{u}} (pos : η ≠ 0) (X : Type u) [Preorder X] :
    (X × (OtherCoordinates pos → X)) ≃o (η.toType → X) where
  toFun f x := ((ordinalPowerIndex pos).symm x).elim f.1 f.2
  invFun g := (g (ordinalPowerZero pos),fun j => g j.1)
  left_inv f := by
    apply Prod.ext
    · simp [ordinalPowerIndex,Equiv.optionSubtypeNe_symm_self]
    · funext j; simp [ordinalPowerIndex,Equiv.optionSubtypeNe_symm_of_ne j.2]
  right_inv g := by
    funext x; change (((ordinalPowerIndex pos).symm x).elim _ _) = g x
    generalize e : (ordinalPowerIndex pos).symm x = t
    have ex := (ordinalPowerIndex pos).symm_apply_eq.1 e
    cases t <;> simp [ex,ordinalPowerIndex]
  map_rel_iff' := by
    intro f g
    constructor
    · intro h
      exact ⟨by simpa [ordinalPowerIndex,Equiv.optionSubtypeNe_symm_self] using h (ordinalPowerZero pos),
        fun j => by simpa [ordinalPowerIndex,Equiv.optionSubtypeNe_symm_of_ne j.2,j.2] using h j.1⟩
    · intro h x
      change ((ordinalPowerIndex pos).symm x).elim f.1 f.2 ≤ ((ordinalPowerIndex pos).symm x).elim g.1 g.2
      cases (ordinalPowerIndex pos).symm x with
      | none => exact h.1
      | some j => exact h.2 j

end
end Threading
