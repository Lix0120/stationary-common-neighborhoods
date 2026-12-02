import StationaryPH.Forcing.NameRecursion
import StationaryPH.Forcing.ExtensionChoice

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {N M : Set ZFSet.{u}} {P : Type u} {w : P → ZFSet.{u}} {G : Set P}

private def pick (g p y : ZFSet.{u}) : ZFSet.{u} := ({y} : ZFSet).sep (fun _ => p ∈ g)

private def pickOp (N₀ : ZFCMinus N) (g : N) : DefinableOperation N (pick g.1) where
  Param := Unit
  params := fun _ => g
  formula :=
    let p := Sum.inl ()
    let y := Sum.inr (Sum.inl ())
    let z := Sum.inr (Sum.inr (Sum.inl ()))
    let t := Sum.inr (Sum.inr (Sum.inr ()))
    allSets fun i a => (isMem a (i z)).iff (isEq a (i y) ⊓ isMem (i p) (i t))
  closed := by
    intro p y hp hy
    by_cases h : p ∈ g.1
    · have he : pick g.1 p y = {y} := by apply ZFSet.ext; intro a; simp [pick,h]
      rw [he]; exact N₀.insert_mem hy N₀.empty_mem
    · have he : pick g.1 p y = ∅ := by apply ZFSet.ext; intro a; simp [pick,h]
      rw [he]; exact N₀.empty_mem
  realizes := by
    intro p y z
    simp only [realize_allSets,Language.Formula.realize_iff,Language.Formula.realize_inf,realize_isMem,realize_isEq,extend,Sum.elim_inl,Sum.elim_inr]
    constructor
    · intro h
      apply ZFSet.ext
      intro a
      rw [pick,ZFSet.mem_sep,ZFSet.mem_singleton]
      exact ⟨fun ha => (h ⟨a,N₀.transitive z.2 ha⟩).1 ha,fun ⟨ha,hp⟩ => ha.symm ▸ (h y).2 ⟨rfl,hp⟩⟩
    · intro h a
      rw [h,pick,ZFSet.mem_sep,ZFSet.mem_singleton]

private def tagValue (g p y : ZFSet.{u}) := pick g (secondCoord p) y.sUnion

private def tagValueOp (N₀ : ZFCMinus N) (g : N) : DefinableOperation N (tagValue g.1) :=
  (pickOp N₀ g).comp (.ofFormula (coordOperation N₀ true))
    ((DefinableOperation.ofFormula (sUnionOperation N₀)).comp .right .right)

private theorem sUnion_recursion_eq_val (hw : Function.Injective w) (τ : Name P) :
    (nameRecursion w (tagValue (subsetCode w G)) τ).sUnion = τ.val G := by
  induction τ with | mk I τ s ih =>
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_sUnion,Name.mem_val_iff_tag]
    simp only [nameRecursion,ZFSet.mem_range,tagValue,secondCoord_pair,pick,
      exists_exists_eq_and,ZFSet.mem_sep,ZFSet.mem_singleton,ih,val_mem_subsetCode hw]
    constructor
    · rintro ⟨y,⟨i,rfl⟩,h⟩
      obtain ⟨h₁,h₂⟩ := ZFSet.mem_sep.1 h
      exact ⟨i,h₂,(ZFSet.mem_singleton.1 h₁).symm⟩
    · rintro ⟨i,h,he⟩
      exact ⟨_,⟨i,rfl⟩,ZFSet.mem_sep.2 ⟨ZFSet.mem_singleton.2 he.symm,h⟩⟩

/-- If the code of G and the code of τ are in N, then τ[G] is in N. -/
theorem ZFCMinus.nameValue_mem (N₀ : ZFCMinus N) (hw : Function.Injective w)
    (hG : subsetCode w G ∈ N) (τ : Name P) (ht : τ.code w ∈ N) : τ.val G ∈ N := by
  rw [← sUnion_recursion_eq_val hw]
  exact N₀.union_mem ((tagValueOp N₀ ⟨_,hG⟩).nameRecursion_mem N₀ w τ ht)

/-- M[G] is contained in every transitive model of ZFC⁻ containing M and G. -/
theorem extension_subset_of_generic_mem (N₀ : ZFCMinus N) (hMN : M ⊆ N)
    (hw : Function.Injective w) (hG : subsetCode w G ∈ N) : extension M w G ⊆ N := by
  rintro _ ⟨τ,hτ,rfl⟩
  exact N₀.nameValue_mem hw hG τ (hMN hτ)

end
end Forcing.SetFormula
