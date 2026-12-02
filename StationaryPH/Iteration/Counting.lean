import StationaryPH.Levy.BoundedPowerCardinal
import StationaryPH.Iteration.ValidFamilies
import StationaryPH.Iteration.Equivalence

namespace Collapse
open Set Cardinal
universe u
noncomputable section
variable {ν κ : Cardinal.{u}}

/-- The partial-function collapse at the coordinate κ has size κ. -/
theorem Condition.cardinal (hn : ℵ₀ ≤ ν) (hlt : ν < κ) (hp : κ ^< κ = κ) :
    #(Condition ν κ.ord.toType) = κ := by
  classical
  let code (p : Condition ν κ.ord.toType) (i : ν.ord.toType) : Option κ.ord.toType :=
    if h : i ∈ p.dom then some (p.value ⟨i,h⟩) else none
  have le (p q : Condition ν κ.ord.toType) (h : code p = code q) : p ≤ q := by
    have sub : q.dom ⊆ p.dom := by
      intro i hi
      by_contra hx
      simpa only [code,dif_neg hx,dif_pos hi,reduceCtorEq] using congrFun h i
    exact ⟨sub,fun i => Option.some.inj (by simpa only [code,dif_pos i.2,dif_pos (sub i.2)] using congrFun h i.1)⟩
  have inj : Function.Injective code := fun _ _ h => le_antisymm (le _ _ h) (le _ _ h.symm)
  apply le_antisymm
  · have upper := mk_le_of_injective inj
    simp only [mk_arrow,mk_option,mk_ord_toType,lift_id,add_one_eq (hn.trans hlt.le)] at upper
    exact upper.trans ((le_powerlt κ hlt).trans_eq hp)
  · letI : Nonempty ν.ord.toType := mk_ne_zero_iff.mp ((mk_ord_toType ν).trans_ne (aleph0_pos.trans_le hn).ne')
    let i : ν.ord.toType := Classical.arbitrary _
    let C (a : κ.ord.toType) : Condition ν κ.ord.toType := ⟨Iic i,small_Iic hn i,fun _ => a⟩
    have D (a : κ.ord.toType) : code (C a) i = some a := dif_pos (show i ∈ Iic i from mem_Iic.2 le_rfl)
    have ci : Function.Injective C := fun a b h => Option.some.inj
      ((D a).symm.trans ((congrArg (fun p => code p i) h).trans (D b)))
    simpa only [mk_ord_toType] using mk_le_of_injective ci

end
end Collapse

namespace Threading.Material
open Set Cardinal FirstOrder Levy Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {ν κ : Cardinal.{u}} {A : Type u} [AddCommGroup A]

/-- The cardinal bounds for the dense isomorphism (7.1) after the two generic extensions.
The second forcing is R, on the material codes of its conditions. -/
theorem collapse_counting (v : ZFCMinus V) (pw : HasPowerSet V) (s : StrongLimitIn V κ)
    (hn : ν.IsRegular) (hlt : ν < κ) (kV : ordinalSet κ ∈ V) (c : A ↪ ZFSet.{u}) (small : #A ≤ κ) :
    let D := Levy.collapse v ν (aleph0_pos.trans_le hn.1) (ordinalSet ν) (ordinalSet κ)
    let w := Approx.code (K := κ.ord.toType) (entryCoding c)
    ∀ (G : Set D.Condition) (r : Set (Approx κ.ord.toType A)), GenericOver V D.code G →
      let W := extension V D.code G
      ZFSet.range w ∈ W → GenericOver W w r → extension W w r = Set.univ →
        κ = Order.succ ν ∧ κ ^< κ = κ ∧ #(Paired κ.ord.toType A) = κ ∧
        #(Collapse.Condition ν κ.ord.toType) = κ ∧ #(Paired κ.ord.toType A × Collapse.Condition ν κ.ord.toType) = κ := by
  intro D w G r gen W carrier genR ambient
  have nV := v.transitive kV (mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal ν) ((size_ordinalSet ν).trans_lt hlt))
  have hP : D.carrier ∈ V := carrier_mem v pw nV nV kV
  let p := D.posetIn v hP
  let wm := p.extension_zfc v D.code_injective gen
  have sem := successor_in_extension v hn.1 hlt kV hP G gen
  have succ := eq_succ_of_collapsed wm.transitive hlt sem.2.1.1 sem.2.2.2
  have hk : κ.IsRegular := succ ▸ isRegular_succ hn.1
  letI := Cardinal.toTypeOrderBot (aleph0_pos.trans_le hk.1).ne'
  have q := Approx.posetIn (entryCoding c) wm carrier
  have powers := (powerlt_two_extensions v pw s hn hlt kV G gen q (Approx.code_injective _) r genR
    (Approx.distributive hk) ambient).2
  have paired := Paired.cardinal (hn.1.trans_lt hlt) powers.le small
  have coord := Collapse.Condition.cardinal hn.1 hlt powers
  exact ⟨succ,powers,paired,coord,by rw [mk_prod,lift_id,lift_id,paired,coord,mul_eq_self hk.1]⟩

/-- Equation (7.1) with its counting hypothesis discharged in the generic extension. -/
theorem collapse_dense_equivalence (v : ZFCMinus V) (pw : HasPowerSet V) (s : StrongLimitIn V κ)
    (hn : ν.IsRegular) (hlt : ν < κ) (kV : ordinalSet κ ∈ V) (c : A ↪ ZFSet.{u}) (small : #A ≤ κ) :
    let D := Levy.collapse v ν (aleph0_pos.trans_le hn.1) (ordinalSet ν) (ordinalSet κ)
    let w := Approx.code (K := κ.ord.toType) (entryCoding c)
    ∀ (G : Set D.Condition) (r : Set (Approx κ.ord.toType A)), GenericOver V D.code G →
      let W := extension V D.code G
      ZFSet.range w ∈ W → GenericOver W w r → extension W w r = Set.univ →
      ∃ (S : Set (Paired κ.ord.toType A × Collapse.Condition ν κ.ord.toType))
        (T : Set (Collapse.Condition ν κ.ord.toType)), (∀ p, ∃ q ∈ S, q ≤ p) ∧
          (∀ p, ∃ q ∈ T, q ≤ p) ∧ Nonempty (S ≃o T) := by
  intro D w G r gen W carrier genR ambient
  obtain ⟨succ,powers,_⟩ := collapse_counting v pw s hn hlt kV c small G r gen carrier genR ambient
  exact Collapse.paired_collapse_equivalence hn (succ ▸ isRegular_succ hn.1) hlt.le (hn.1.trans_lt hlt) powers.le small

end
end Threading.Material
