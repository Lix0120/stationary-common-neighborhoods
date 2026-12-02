import StationaryPH.Levy.Ground
import Mathlib.Order.Antichain

namespace Levy
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {ν κ : Cardinal.{u}} {hinf : ℵ₀ ≤ ν}
local notation "D" => groundPoset ν κ hinf

/-- The chain condition from regularity and the cardinalities of the bounded stages. -/
theorem chainCondition_of_stages (hk : κ.IsRegular) (hν : ν.IsRegular) (hlt : ν < κ)
    (small : ∀ a : κ.ord.toType, #{p : (D).Condition // Below a p} < κ)
    (A : Set (D).Condition) (hA : IsAntichain Compatible A) : #A < κ := by
  classical
  let witness (q : (D).Condition) : (D).Condition :=
    if H : ∃ a ∈ A, Compatible q a then H.choose else q
  have hw (q : (D).Condition) (H : ∃ a ∈ A, Compatible q a) : witness q ∈ A ∧ Compatible q (witness q) := by
    simpa only [witness,dif_pos H] using H.choose_spec
  choose bound hbound using fun q : (D).Condition => below_some hk hlt (witness q)
  have grow (a : κ.ord.toType) := upperBound hk (small a)
    (fun q : {p : (D).Condition // Below a p} => bound q.1)
  choose next hnext using grow
  have step (i : ν.ord.toType) (v : Iio i → κ.ord.toType) := upperBound hk
    ((mk_Iio_ord_toType i).trans hlt) (fun j => max (v j) (next (v j)))
  let f : ν.ord.toType → κ.ord.toType := wellFounded_lt.fix fun i before =>
    (step i (fun j : Iio i => before j.1 j.2)).choose
  have hf {i j : ν.ord.toType} (h : i < j) : max (f i) (next (f i)) < f j := by
    have he : f j = (step j (fun k : Iio j => f k.1)).choose := WellFounded.fix_eq _ _ _
    rw [he]; exact (step j (fun k : Iio j => f k.1)).choose_spec ⟨i,h⟩
  have hincr {i j : ν.ord.toType} (h : i < j) : f i < f j := (le_max_left _ _).trans_lt (hf h)
  obtain ⟨t,ht⟩ := upperBound hk ((mk_ord_toType ν).trans_lt hlt) f
  let InCut (z : ZFSet.{u}) := ∃ i, firstOrdinal z ∈ ordinalValue (f i)
  have allBelow (p : (D).Condition) (hp : p ∈ A) : Below t p := by
    let x := ((D).code p).sep InCut
    have sub : x ⊆ (D).code p := fun _ hz => (ZFSet.mem_sep.1 hz).1
    have vx := (ground_valid p).subset sub
    let q := (D).ofMem x (mem_carrier.2 ⟨Set.mem_univ _,vx⟩)
    have hq : (D).code q = x := (D).code_ofMem _ _
    have hpq : p ≤ q := by
      change (D).code q ⊆ (D).code p
      rw [hq]
      exact sub
    have W := hw q ⟨p,hp,p,hpq,le_rfl⟩
    have indices (i : Shrink.{u} x.toSet) := (ZFSet.mem_sep.1 (show groundElement x i ∈ x from ((equivShrink _).symm i).2)).2
    choose g hg using indices
    obtain ⟨m,hm⟩ := upperBound hν vx.small g
    have hq0 : Below (f m) q := by
      intro z hz
      have hx : z ∈ x := hq ▸ hz
      let i := equivShrink x.toSet ⟨z,hx⟩
      have he : groundElement x i = z := by simp [i,groundElement]
      exact ((ordinalSet_isOrdinal κ).mem (ZFSet.mem_range.2 ⟨f m,rfl⟩)).mem_trans (he ▸ hg i) (ordinalValue_mem_of_lt (hincr (hm i)))
    letI := Cardinal.noMaxOrder hν.1
    obtain ⟨n,hn⟩ := exists_gt m
    have hbefore : bound q < f n :=
      (hnext _ ⟨q,hq0⟩).trans ((le_max_right _ _).trans_lt (hf hn))
    have hlow := below_mono hbefore (hbound q)
    have compat := compatible_of_agreement p (witness q) (by
      intro k a b hpa hwb
      have H := hlow (ZFSet.pair k b) hwb
      have hcut : InCut (ZFSet.pair k a) := ⟨n,by simpa only [firstOrdinal,firstCoord_pair] using H⟩
      obtain ⟨s,hsq,hsw⟩ := W.2
      have hqa : ZFSet.pair k a ∈ (D).code q := hq ▸ ZFSet.mem_sep.2 ⟨hpa,hcut⟩
      exact (ground_valid s).functional _ _ _ (hsq hqa) (hsw hwb))
    have he := hA.eq hp W.1 compat
    exact he.symm ▸ below_mono (ht n) hlow
  let inc (p : A) : {q : (D).Condition // Below t q} := ⟨p.1,allBelow p.1 p.2⟩
  have hi : Function.Injective inc := fun _ _ h => Subtype.ext (congrArg (fun z : {q : (D).Condition // Below t q} => z.1) h)
  exact (mk_le_of_injective hi).trans_lt (small t)

/-- The Lévy collapse has the κ-chain condition for regular ν and inaccessible κ. -/
theorem chainCondition (hk : κ.IsInaccessible) (hν : ν.IsRegular) (hlt : ν < κ)
    (A : Set (D).Condition) (hA : IsAntichain Compatible A) : #A < κ :=
  chainCondition_of_stages hk.2.1 hν hlt (below_small hk hlt) A hA

end
end Levy
