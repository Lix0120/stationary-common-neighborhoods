import StationaryPH.Levy.EqualDomains
import StationaryPH.Iteration.DenseGeneric

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {ν : Cardinal.{u}} {l h a b x : ZFSet.{u}}

private theorem replace_mem (m : ZFCMinus M) (ha : a ∈ M) (hb : b ∈ M) (hx : x ∈ M) :
    replaceDomain a b x ∈ M :=
  union_mem_model m.separationReplacement (m.diff_mem hx ha) hb

private theorem swap_mem (m : ZFCMinus M) (ha : a ∈ M) (hb : b ∈ M) (hx : x ∈ M) :
    swapDomains a b x ∈ M := by
  classical
  unfold swapDomains
  split
  · exact replace_mem m ha hb hx
  · split
    · exact replace_mem m hb ha hx
    · exact hx

private def replaceF {α : Type} (m : ZFCMinus M) (a b x y : α) : Fml α :=
  exSets fun i z => (diffOperation m).formula z (i x) (i a) ⊓ (unionOperation m).formula (i y) z (i b)

private theorem realize_replaceF {α : Type} (m : ZFCMinus M) (ρ : α → M) (a b x y : α) :
    (replaceF m a b x y).Realize ρ ↔ (ρ y).1 = replaceDomain (ρ a).1 (ρ b).1 (ρ x).1 := by
  simp only [replaceF,realize_exSets,Language.Formula.realize_inf,(unionOperation m).realize,
    (diffOperation m).realize,extend,Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun ⟨_,he,hy⟩ => hy.trans (congrArg (· ∪ (ρ b).1) he),fun he => ⟨⟨_,m.diff_mem (ρ x).2 (ρ a).2⟩,rfl,he⟩⟩

private def swapF {α : Type} (m : ZFCMinus M) (a b x y : α) : Fml α :=
  ((isSubset a x).imp (replaceF m a b x y)) ⊓ ((isSubset a x).not.imp
    (((isSubset b x).imp (replaceF m b a x y)) ⊓ ((isSubset b x).not.imp (isEq y x))))

private theorem realize_swapF {α : Type} (m : ZFCMinus M) (ρ : α → M) (a b x y : α) :
    (swapF m a b x y).Realize ρ ↔ (ρ y).1 = swapDomains (ρ a).1 (ρ b).1 (ρ x).1 := by
  classical
  simp only [swapF,Language.Formula.realize_inf,Language.Formula.realize_imp,Language.Formula.realize_not,
    realize_isSubset m.transitive,realize_replaceF,realize_isEq,swapDomains]
  split <;> rename_i ha <;> simp [ha]
  split <;> rename_i hb <;> simp [hb]

namespace EqualDomains
variable (m : ZFCMinus M) (hi : ℵ₀ ≤ ν) (l h : ZFSet.{u})
private abbrev collapseIn (v : ZFCMinus M) (hv : ℵ₀ ≤ ν) (low high : ZFSet.{u}) :=
  collapse v ν (aleph0_pos.trans_le hv) low high
variable (a b : (collapseIn m hi l h).Condition)
private abbrev domain : Set (collapseIn m hi l h).Condition :=
  {p : (collapseIn m hi l h).Condition | Covers ((collapseIn m hi l h).code p) ((collapseIn m hi l h).code a)}

variable (e : EqualDomains ν l h ((collapseIn m hi l h).code a) ((collapseIn m hi l h).code b))
include e
private def act (x : domain m hi l h a) : domain m hi l h a := by
  let z := swapDomains ((collapseIn m hi l h).code a) ((collapseIn m hi l h).code b) ((collapseIn m hi l h).code x.1)
  have hx := mem_carrier.1 ((collapseIn m hi l h).code_mem x.1)
  have ha := (mem_carrier.1 ((collapseIn m hi l h).code_mem a)).1
  have hb := (mem_carrier.1 ((collapseIn m hi l h).code_mem b)).1
  have hz : z ∈ M := swap_mem m ha hb hx.1
  have valid : Valid ν l h z := e.valid hi hx.2
  have vz : z ∈ (collapseIn m hi l h).carrier := mem_carrier.2 ⟨hz,valid⟩
  exact ⟨(collapseIn m hi l h).ofMem z vz,(show Covers ((collapseIn m hi l h).code ((collapseIn m hi l h).ofMem z vz)) ((collapseIn m hi l h).code a) by rw [(collapseIn m hi l h).code_ofMem]; exact e.covers x.2)⟩

private theorem act_code (x : domain m hi l h a) :
    (collapseIn m hi l h).code (act m hi l h a b e x).1 = swapDomains ((collapseIn m hi l h).code a) ((collapseIn m hi l h).code b) ((collapseIn m hi l h).code x.1) :=
  (collapseIn m hi l h).code_ofMem _ _

private theorem act_invol (x : domain m hi l h a) : act m hi l h a b e (act m hi l h a b e x) = x := by
  apply Subtype.ext; apply (collapseIn m hi l h).code_injective
  rw [act_code,act_code,e.involution hi (mem_carrier.1 ((collapseIn m hi l h).code_mem x.1)).2]

private theorem act_mono : Monotone (act m hi l h a b e) := by
  intro x y hxy
  change (collapseIn m hi l h).code _ ⊆ (collapseIn m hi l h).code _
  rw [act_code,act_code]
  exact e.monotone (mem_carrier.1 ((collapseIn m hi l h).code_mem x.1)).2.functional hxy y.2

def iso : domain m hi l h a ≃o domain m hi l h a where
  toFun := act m hi l h a b e
  invFun := act m hi l h a b e
  left_inv := act_invol m hi l h a b e
  right_inv := act_invol m hi l h a b e
  map_rel_iff' := by
    intro x y
    change act m hi l h a b e x ≤ act m hi l h a b e y ↔ x ≤ y
    refine ⟨fun H => ?_,fun H => act_mono m hi l h a b e H⟩
    simpa only [act_invol] using act_mono m hi l h a b e H

theorem iso_code (x : domain m hi l h a) : (collapseIn m hi l h).code ((iso m hi l h a b e x).1) =
    swapDomains ((collapseIn m hi l h).code a) ((collapseIn m hi l h).code b) ((collapseIn m hi l h).code x.1) := act_code m hi l h a b e x

theorem iso_mem (hc : (collapseIn m hi l h).carrier ∈ M) : DenseIso.code (collapseIn m hi l h).code (collapseIn m hi l h).code (iso m hi l h a b e) ∈ M := by
  let E := iso m hi l h a b e
  let z := DenseIso.code (collapseIn m hi l h).code (collapseIn m hi l h).code E
  let n := (collapseIn m hi l h).posetIn m hc
  let φ : Fml (Unit ⊕ Fin 3) := exIn (.inr 0) fun i x => exIn (i (.inr 0)) fun j y =>
    isPair (j (i (.inl ()))) (j x) y ⊓ (coversF (j x) (j (i (.inr 1))) ⊓
      swapF m (j (i (.inr 1))) (j (i (.inr 2))) (j x) y)
  have memz (t : ZFSet) : t ∈ z ↔ ∃ x ∈ (collapseIn m hi l h).carrier, ∃ y ∈ (collapseIn m hi l h).carrier, t = ZFSet.pair x y ∧
      Covers x ((collapseIn m hi l h).code a) ∧ y = swapDomains ((collapseIn m hi l h).code a) ((collapseIn m hi l h).code b) x := by
    change t ∈ ZFSet.range _ ↔ _
    rw [ZFSet.mem_range]
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨_,(collapseIn m hi l h).code_mem p.1,_,(collapseIn m hi l h).code_mem (E p).1,rfl,p.2,iso_code m hi l h a b e p⟩
    · rintro ⟨x,hx,y,_,rfl,hcov,rfl⟩
      let p : domain m hi l h a := ⟨(collapseIn m hi l h).ofMem x hx,by change Covers ((collapseIn m hi l h).code _) _; rw [Poset.code_ofMem]; exact hcov⟩
      have hp : (collapseIn m hi l h).code p.1 = x := (collapseIn m hi l h).code_ofMem _ _
      exact ⟨p,congrArg₂ ZFSet.pair hp ((iso_code m hi l h a b e p).trans (congrArg _ hp))⟩
  have H := m.sep_mem m.transitive φ ![⟨_,hc⟩,⟨_,n.conditions a⟩,⟨_,n.conditions b⟩] (m.prod_mem hc hc)
    (fun t => t ∈ z) (by
      intro t _; change _ ↔ t.1 ∈ z; rw [memz]
      simp only [φ,realize_exIn m.transitive,Language.Formula.realize_inf,realize_isPair m.transitive,
        realize_coversF m,realize_swapF,extend,Sum.elim_inl,Sum.elim_inr,exists_prop]; rfl)
  have he : (ZFSet.prod (collapseIn m hi l h).carrier (collapseIn m hi l h).carrier).sep (· ∈ z) = z := by
    apply ZFSet.ext; intro t; rw [ZFSet.mem_sep]
    refine ⟨And.right,fun ht => ⟨?_,ht⟩⟩
    obtain ⟨_,hx,_,hy,rfl,_⟩ := (memz t).1 ht
    exact ZFSet.pair_mem_prod.2 ⟨hx,hy⟩
  change z ∈ M
  exact he ▸ H

end EqualDomains
end
end Levy
