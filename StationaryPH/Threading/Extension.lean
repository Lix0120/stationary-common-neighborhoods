import StationaryPH.Threading.Rows

namespace Threading

open Set
universe u v
variable {K : Type u} [LinearOrder K] {A : Type v} [AddCommGroup A] {δ γ : K}

private abbrev old (a : Iio δ) : Iic δ := ⟨a.val,a.prop.le⟩
private abbrev last (δ : K) : Iic δ := ⟨δ,le_rfl⟩

/-- The new row is `φ αγ = -ψ α`. -/
def addLast (Φ : Two (Iio δ) A) (Ψ : One (Iio δ) A) : Two (Iic δ) A := fun a b hab =>
  if hb : b.val < δ then Φ ⟨a.val,hab.trans hb⟩ ⟨b.val,hb⟩ hab else -Ψ ⟨a.val,hab.trans_le b.prop⟩

/-- Observation 7.1. The extension is coherent exactly when its new rows give a trivializer. -/
theorem addLast_coherent_iff (Φ : Two (Iio δ) A) (hΦ : TwoCoherent Φ) (Ψ : One (Iio δ) A) :
    TwoCoherent (addLast Φ Ψ) ↔ Trivializes Φ Ψ := by
  constructor
  · intro h a b hab
    have he := h (old a) (old b) (last δ) hab b.prop
    have hb : b.val < δ := b.prop
    simp [addLast,old,last,hb] at he
    calc
      _ = rowClass (res hab.le (Ψ b)) + (-rowClass (res hab.le (Ψ b)) + rowClass (Φ a b hab)) := by abel
      _ = _ := by rw [← he]; abel
  · intro h a b c hab hbc
    by_cases hc : c.val < δ
    · simpa only [addLast,dif_pos hc,dif_pos (hbc.trans hc)] using hΦ ⟨a.val,hab.trans (hbc.trans hc)⟩
        ⟨b.val,hbc.trans hc⟩ ⟨c.val,hc⟩ hab hbc
    · have hb := hbc.trans_le c.prop
      simp only [addLast,dif_neg hc,dif_pos hb,res_neg,rowClass_neg]
      rw [h ⟨a.val,hab.trans hb⟩ ⟨b.val,hb⟩ hab]
      abel

/-- The one-family `ψ α + φ αγ` below γ. -/
def difference (Φ : Two (Iic γ) A) (Ψ : One (Iio γ) A) : One (Iio γ) A :=
  fun a => Ψ a + Φ (old a) (last γ) a.prop

/-- Observation 7.1. Trivializing below γ is equivalent to one-coherence of the difference. -/
theorem trivializes_iff_difference (Φ : Two (Iic γ) A) (hΦ : TwoCoherent Φ) (Ψ : One (Iio γ) A) :
    Trivializes (restrictTwo Iio_subset_Iic_self Φ) Ψ ↔ OneCoherent (difference Φ Ψ) := by
  constructor
  · intro h a b hab
    have eqn := hΦ (old a) (old b) (last γ) hab b.prop
    have ht := h a b hab
    change rowClass (Φ (old a) (old b) hab) = _ at ht
    simp only [difference,res_add,rowClass_add]
    rw [eqn,ht]
    abel
  · intro h a b hab
    have eqn := hΦ (old a) (old b) (last γ) hab b.prop
    have ht := h a b hab
    simp only [difference,res_add,rowClass_add,eqn] at ht
    change rowClass (Φ (old a) (old b) hab) = _
    apply eq_sub_iff_add_eq.mpr
    apply add_right_cancel (b := rowClass (res hab.le (Φ (old b) (last γ) b.prop)))
    calc
      _ = rowClass (Ψ a) + (rowClass (res hab.le (Φ (old b) (last γ) b.prop)) + rowClass (Φ (old a) (old b) hab)) := by abel
      _ = _ := ht.symm

/-- The canonical trivializer below a last vertex δ, extended by `ψ δ = 0`. -/
def topThread (Φ : Two (Iic δ) A) : One (Iic δ) A := fun a =>
  if ha : a.val < δ then -Φ a (last δ) ha else 0

theorem topThread_trivializes (Φ : Two (Iic δ) A) (hΦ : TwoCoherent Φ) : Trivializes Φ (topThread Φ) := by
  intro a b hab
  have ha := hab.trans_le b.prop
  by_cases hb : b.val < δ
  · have he := hΦ a b (last δ) hab hb
    simp only [topThread,dif_pos ha,dif_pos hb,res_neg,rowClass_neg,he]
    abel
  · have eb : b = last δ := Subtype.ext (le_antisymm b.prop (le_of_not_gt hb))
    subst b
    simp [topThread,ha,last]

/-- Extend a one-family by zero on all new vertices. -/
def extendOne (Ψ : One (Iic δ) A) : One (Iic γ) A := fun a =>
  if h : a.val ≤ δ then Ψ ⟨a.val,h⟩ else 0

private def extendTwo (Φ : Two (Iic δ) A) (Ψ : One (Iic δ) A) : Two (Iic γ) A := fun a b hab =>
  if hb : b.val ≤ δ then Φ ⟨a.val,hab.le.trans hb⟩ ⟨b.val,hb⟩ hab else -extendOne Ψ a

/-- Lemma 7.2. Every two-coherent family through δ extends to a two-coherent family through γ. -/
theorem exists_coherent_extension (hδγ : δ ≤ γ) (Φ : Two (Iic δ) A) (hΦ : TwoCoherent Φ) :
    ∃ Φ' : Two (Iic γ) A, TwoCoherent Φ' ∧ restrictTwo (Iic_subset_Iic.mpr hδγ) Φ' = Φ := by
  let Ψ := topThread Φ
  have ht := topThread_trivializes Φ hΦ
  refine ⟨extendTwo Φ Ψ, Trivializes.coherent (Ψ := extendOne Ψ) ?_, ?_⟩
  · intro a b hab
    by_cases hb : b.val ≤ δ
    · simp only [extendTwo,dif_pos hb,extendOne,dif_pos (hab.le.trans hb)]
      exact ht ⟨a.val,hab.le.trans hb⟩ ⟨b.val,hb⟩ hab
    · simp only [extendTwo,dif_neg hb, rowClass_neg, show extendOne Ψ b = 0 by simp [extendOne,hb], res_zero,rowClass_zero,zero_sub]
  · funext a b hab
    change (if h : b.val ≤ δ then _ else _) = _
    rw [dif_pos (show b.val ≤ δ from b.prop)]

end Threading
