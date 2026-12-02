import StationaryPH.Square.GodelHierarchy
import StationaryPH.Square.JensenCodes
import StationaryPH.Square.JensenHull
import StationaryPH.Forcing.HereditarySize
import Mathlib.ModelTheory.Skolem

namespace Square.Jensen
open Set Cardinal FirstOrder Forcing Forcing.SetFormula
universe u
noncomputable section

theorem Hull.collapse_of_transitive_subset {T : ZFSet.{u}} (ht : T.IsTransitive) {S : Set ZFSet.{u}}
    (sub : T.toSet ⊆ S) {x : ZFSet.{u}} (hx : x ∈ T) : Hull.collapse S x = x := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
    apply ZFSet.ext; intro z
    rw [Hull.mem_collapse]
    exact ⟨fun ⟨y,hy,_,e⟩ => ((ih y hy (ht _ hx hy)).symm.trans e) ▸ hy,fun hz =>
      ⟨z,hz,sub (ht _ hx hz),ih z hz (ht _ hx hz)⟩⟩

private theorem language_card : setLanguage.card ≤ ℵ₀ := by
  let f : setLanguage.Symbols → ℕ := fun _ => 0
  apply (mk_le_of_injective (f := f) ?_).trans_eq mk_nat
  rintro (⟨_,i⟩ | ⟨_,i⟩) (⟨_,j⟩ | ⟨_,j⟩) _
  · exact nomatch i
  · exact nomatch i
  · exact nomatch j
  · cases i; cases j; rfl

private def carrier {W : Set ZFSet.{u}} (S : setLanguage.ElementarySubstructure W) : Set ZFSet.{u} :=
  Set.range (fun z : S => z.1.1)

private def carrierIso {W : Set ZFSet.{u}} (S : setLanguage.ElementarySubstructure W) : S ≃[setLanguage] carrier S where
  toEquiv := Equiv.ofInjective (fun z : S => z.1.1) (fun _ _ e => Subtype.ext (Subtype.ext e))
  map_fun' := fun {_} f => nomatch f
  map_rel' := fun {_} R => by cases R; intro v; rfl

private theorem small_level {β : Ordinal.{u}} {x T : ZFSet.{u}} (tr : T.IsTransitive) (hx : x ∈ T)
    (sub : T ⊆ level β) {μ : Cardinal.{u}} (hm : ℵ₀ ≤ μ) (ts : Levy.size T ≤ μ) (hmβ : μ ≤ Levy.size (level β)) :
    ∃ γ : Ordinal.{u}, Levy.size (level γ) ≤ μ ∧ x ∈ level γ := by
  let W := (level β).toSet
  haveI : Nonempty W := ⟨⟨x,sub hx⟩⟩
  let A : Set W := {z | z.1 ∈ T}
  let f (z : A) : T.toSet := ⟨z.1.1,z.2⟩
  have fi : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : T.toSet => z.1) h))
  have cT : #T.toSet = lift.{u+1} (Levy.size T) := (lift_mk_shrink'' _).symm
  have cW : #W = lift.{u+1} (Levy.size (level β)) := (lift_mk_shrink'' _).symm
  obtain ⟨M,hA,hM⟩ := setLanguage.exists_elementarySubstructure_card_eq A (lift.{u+1} μ) (aleph0_le_lift.2 hm)
    (by simpa only [lift_id] using (mk_le_of_injective fi).trans (cT.le.trans (lift_le.2 ts)))
    (by rw [lift_uzero]; exact (lift_le.2 language_card).trans (by rw [lift_aleph0]; exact aleph0_le_lift.2 hm))
    (by simpa only [lift_id] using (lift_le.2 hmβ).trans cW.ge)
  let S := carrier M
  let e := carrierIso M
  let incl := M.subtype.comp e.symm.toElementaryEmbedding
  have inc (y : S) : (incl y).1 = y.1 := congrArg (fun z : S => z.1) (e.apply_symm_apply y)
  have included : T.toSet ⊆ S := fun y hy => ⟨⟨⟨y,sub hy⟩,hA (show (⟨y,sub hy⟩ : W) ∈ A from hy)⟩,rfl⟩
  obtain ⟨γ,j,allS,allJ⟩ := Hull.uncollapse S incl inc
  have bound : #(level γ).toSet ≤ #M := by
    choose g hg using allJ
    exact mk_le_of_injective (e.symm.injective.comp (fun a b h => j.injective ((hg a).trans ((congrArg incl h).trans (hg b).symm))))
  have size : lift.{u+1} (Levy.size (level γ)) ≤ lift.{u+1} μ := by
    rw [lift_mk_shrink'']
    exact bound.trans (by simpa only [lift_id] using hM.le)
  obtain ⟨z,hz,_⟩ := allS ⟨x,included hx⟩
  have eq : z.1 = x := hz.trans (Hull.collapse_of_transitive_subset tr included hx)
  exact ⟨γ,lift_le.1 size,eq ▸ z.2⟩

/-- The constructible elements of Hκ are in Jκ for uncountable κ. -/
theorem mem_level_of_hereditary {κ μ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hm : μ < κ) {x : ZFSet.{u}}
    (hx : x ∈ Constructible.universeL) (hs : HasHereditarySizeLE μ x) : x ∈ level κ.ord := by
  rw [← universeJ_eq_universeL] at hx
  obtain ⟨β,hβ⟩ := hx
  by_cases small : β ≤ κ.ord
  · exact level_mono small hβ
  obtain ⟨T,ht,xt,ct⟩ := hs
  let A := T ∩ level β
  have sub : A ⊆ level β := fun _ h => (ZFSet.mem_inter.1 h).2
  have tsub : A ⊆ T := fun _ h => (ZFSet.mem_inter.1 h).1
  let ν := max ℵ₀ μ
  have hmν : ν < κ := max_lt hκ hm
  have kpos : 0 < β := (Ordinal.zero_le κ.ord).trans_lt (lt_of_not_ge small)
  have bound : ν ≤ Levy.size (level β) := by
    rw [size_level kpos]
    exact (hmν.le.trans (Cardinal.ord_le.1 (lt_of_not_ge small).le)).trans (le_max_right _ _)
  have cA : Levy.size A ≤ ν :=
    (mk_le_of_injective (f := equivShrink T.toSet ∘ Set.inclusion tsub ∘ (equivShrink A.toSet).symm)
      ((equivShrink T.toSet).injective.comp ((Set.inclusion_injective tsub).comp ((equivShrink A.toSet).symm.injective)))).trans
      (ct.trans (le_max_right _ _))
  obtain ⟨γ,cγ,xγ⟩ := small_level (ht.inter (level_transitive β)) (ZFSet.mem_inter.2 ⟨xt,hβ⟩) sub (le_max_left _ _) cA bound
  have γpos : 0 < γ := lt_of_le_of_ne (Ordinal.zero_le γ) (fun he => by rw [← he,level_zero] at xγ; exact ZFSet.not_mem_empty _ xγ)
  rw [size_level γpos] at cγ
  have lt : γ < κ.ord := lt_of_not_ge (fun bad => (not_le_of_gt hmν) ((Cardinal.ord_le.1 bad).trans ((le_max_right _ _).trans cγ)))
  exact level_mono lt.le xγ

theorem mem_level_iff_hereditary {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) {x : ZFSet.{u}} : x ∈ level κ.ord ↔
    x ∈ Constructible.universeL ∧ ∃ μ < κ, HasHereditarySizeLE μ x := by
  refine ⟨fun hx => ?_,fun ⟨h,μ,lt,hs⟩ => mem_level_of_hereditary hκ lt h hs⟩
  obtain ⟨β,hβ,h⟩ := mem_level.1 hx
  let γ := Order.succ β
  have lt : γ < κ.ord := (Cardinal.isLimit_ord hκ.le).succ_lt hβ
  have small : γ.card < κ := lt_of_not_ge fun le => not_le_of_gt lt (Cardinal.ord_le.2 le)
  exact ⟨Constructible.universeL_transitive (level_mem_universeL κ.ord) hx,
    max ℵ₀ γ.card,max_lt hκ small,level γ,level_transitive _,level_succ β ▸ h,size_level_le γ⟩

theorem hereditary_of_subset_transitive {a x : ZFSet.{u}} (tr : a.IsTransitive) (sub : x ⊆ a) :
    HasHereditarySizeLE (max ℵ₀ (Levy.size a)) x := by
  let f : Option (Shrink.{u} a.toSet) → ZFSet.{u} := fun i => i.elim x (groundElement a)
  let T := ZFSet.range f
  have mem {y : ZFSet.{u}} : y ∈ T ↔ y = x ∨ y ∈ a := by
    rw [ZFSet.mem_range]
    refine ⟨fun ⟨i,e⟩ => ?_,fun h => ?_⟩
    · cases i with
      | none => exact Or.inl e.symm
      | some i => exact Or.inr (e ▸ ((equivShrink a.toSet).symm i).2)
    · rcases h with rfl | ha
      · exact ⟨none,rfl⟩
      · exact ⟨some (equivShrink a.toSet ⟨y,ha⟩),congrArg Subtype.val ((equivShrink a.toSet).symm_apply_apply _)⟩
  refine ⟨T,fun y hy z hz => mem.2 (Or.inr ((mem.1 hy).elim (fun e => sub (e ▸ hz)) (fun h => tr y h hz))),
    mem.2 (Or.inl rfl),(card_range_le f).trans ?_⟩
  rw [mk_option]
  exact (add_le_add (le_max_right _ _) (one_le_aleph0.trans (le_max_left _ _))).trans_eq
    (add_eq_self (le_max_left _ _))

theorem constructible_subset_mem {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) {α : Ordinal.{u}} (ha : α < κ.ord)
    {x : ZFSet.{u}} (hx : x ∈ Constructible.universeL) (sub : x ⊆ Constructible.ordinal α) : x ∈ level κ.ord := by
  have ord : Constructible.ordinal α ⊆ level α := fun _ h => by
    obtain ⟨β,lt,rfl⟩ := Constructible.mem_ordinal.1 h
    exact ordinal_mem_of_lt lt
  have hs := hereditary_of_subset_transitive (level_transitive α) (sub.trans ord)
  have small : α.card < κ := lt_of_not_ge fun le => not_le_of_gt ha (Cardinal.ord_le.2 le)
  exact mem_level_of_hereditary hκ (max_lt hκ ((size_level_le _).trans_lt (max_lt hκ small))) hx hs

end
end Square.Jensen
