import StationaryPH.Square.JensenCondensation
import StationaryPH.Square.LimitOrdinal

namespace Square.Jensen
open Set FirstOrder Forcing Forcing.SetFormula
open Constructible (ordinal)
universe u
noncomputable section

theorem transitive_level (α : Ordinal.{u}) : Transitive (level α).toSet :=
  fun {_ _} h hx => level_transitive α _ h hx

/-- If j(α) = μ, then j(J_α) = J_μ for an elementary embedding of J-levels
whose domain contains J_α and its ordinal index. -/
theorem map_level {β δ α μ : Ordinal.{u}} (j : (level β).toSet ↪ₑ[setLanguage] (level δ).toSet)
    (h : α < β) (a : (level β).toSet) (ha : a.1 = ordinal α) (hj : (j a).1 = ordinal μ) :
    (j ⟨level α,level_mem_level h⟩).1 = level μ := by
  let v : Fin 2 → (level β).toSet := ![a,⟨level α,level_mem_level h⟩]
  have H : (levelF.{u} (0 : Fin 2) 1).Realize v := realize_levelF_of_graph
    (transitive_level β) (level_closed β) v ha
    (level_mono (Order.succ_le_iff.2 h) (levelGraph_mem α)) rfl
  exact eq_level_of_realize (transitive_level δ) (level_closed δ) _ hj ((j.map_formula _ v).2 H)

theorem map_delta {W U : Set ZFSet.{u}} (hw : Transitive W) (hu : Transitive U)
    (j : W ↪ₑ[setLanguage] U) {ι : Type} (φ : Delta ι) (v : ι → W) :
    φ.eval (fun i => (j (v i)).1) ↔ φ.eval (fun i => (v i).1) :=
  (φ.absolute hu id (j ∘ v)).symm.trans ((j.map_formula _ v).trans (φ.absolute hw id v))

theorem map_subset {W U : Set ZFSet.{u}} (hw : Transitive W) (hu : Transitive U)
    (j : W ↪ₑ[setLanguage] U) (a b : W) : (j a).1 ⊆ (j b).1 ↔ a.1 ⊆ b.1 := by
  let v : Fin 2 → W := ![a,b]
  exact (realize_isSubset hu (j ∘ v) (0 : Fin 2) 1).symm.trans
    ((j.map_formula _ v).trans (realize_isSubset hw v 0 1))

end
end Square.Jensen

namespace Square.ElementaryLimit
open FirstOrder FirstOrder.Language Forcing Extraction.InternalSets Set
universe u
variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
variable {M : I → Type u} [∀ i, setLanguage.Structure (M i)]
variable (f : ∀ i j, i ≤ j → M i ↪ₑ[setLanguage] M j)
local notation "F" => embeddings f
variable [DirectedSystem M (fun i j h => embeddings f i j h)]
local notation "incl" => DirectLimit.of setLanguage I M F
noncomputable section

private theorem map_mem_level {X : Type u} [setLanguage.Structure X] {β : Ordinal.{u}}
    (e : X ≃[setLanguage] (Jensen.level β).toSet) (x y : X) : (e x).1 ∈ (e y).1 ↔ mem x y :=
  e.map_rel MembershipSymbol.mem ![x,y]

private theorem wf_of_level {X : Type u} [setLanguage.Structure X] {β : Ordinal.{u}}
    (e : X ≃[setLanguage] (Jensen.level β).toSet) : WellFounded (mem (X := X)) :=
  Subrelation.wf (fun {x y} h => ZFSet.rank_lt_of_mem ((map_mem_level e x y).2 h))
    (InvImage.wf (fun x : X => (e x).1.rank) wellFounded_lt)

private theorem ext_of_level {X : Type u} [setLanguage.Structure X] {β : Ordinal.{u}}
    (e : X ≃[setLanguage] (Jensen.level β).toSet) : ∀ x y : X, (∀ z, mem z x ↔ mem z y) → x = y := by
  intro x y h
  apply e.injective
  apply Subtype.ext
  apply Forcing.SetFormula.ext_on (W := (Jensen.level β).toSet)
    (fun _ hx => Jensen.transitive_level β (e x).2 hx) (fun _ hy => Jensen.transitive_level β (e y).2 hy)
  intro z
  obtain ⟨t,rfl⟩ := e.surjective z
  exact (map_mem_level e t x).trans ((h t).trans (map_mem_level e t y).symm)

variable {β : I → Ordinal.{u}} (e : ∀ i, M i ≃[setLanguage] (Jensen.level (β i)).toSet)
variable (upper : ∀ s : ℕ → I, ∃ i, ∀ n, s n ≤ i)

def limitWF := wellFounded f upper MembershipSymbol.mem (fun i => wf_of_level (e i))

private def limitEmbedding (i : I) :
    M i ↪ₑ[setLanguage] (model f (limitWF f e upper)).toSet :=
  (collapseEquiv f (limitWF f e upper) (fun k => ext_of_level (e k))).toElementaryEmbedding.comp (of f i)

/-- The transitive collapse of a countably directed elementary system of J-levels
is a J-level. -/
theorem model_eq_level :
    ∃ δ : Ordinal.{u}, model f (limitWF f e upper) = Jensen.level δ := by
  let i : I := Classical.ofNonempty
  exact Jensen.exists_level_of_elementarilyEquivalent (model_transitive f _) <|
    Language.elementarilyEquivalent_iff.2 (fun φ => (e i).toElementaryEmbedding.map_sentence φ |>.symm.trans
      ((limitEmbedding f e upper i).map_sentence φ))

/-- The elementary direct-limit maps with material codomain J_δ. -/
theorem embeddings_into_level :
    ∃ δ : Ordinal.{u}, ∃ j : ∀ i, M i ↪ₑ[setLanguage] (Jensen.level δ).toSet,
      (∀ i x, (j i x).1 = collapse mem (limitWF f e upper) (incl i x)) ∧
      (∀ i k (hik : i ≤ k) x, j k (f i k hik x) = j i x) ∧ ∀ z, ∃ i x, j i x = z := by
  obtain ⟨δ,hδ⟩ := model_eq_level f e upper
  generalize hm : model f (limitWF f e upper) = t at hδ
  have h : ∃ j : ∀ i, M i ↪ₑ[setLanguage] t.toSet,
      (∀ i x, (j i x).1 = collapse mem (limitWF f e upper) (incl i x)) ∧
      (∀ i k (hik : i ≤ k) x, j k (f i k hik x) = j i x) ∧ ∀ z, ∃ i x, j i x = z := by
    subst t
    let iso := collapseEquiv f (limitWF f e upper) (fun i => ext_of_level (e i))
    refine ⟨fun i => iso.toElementaryEmbedding.comp (of f i),fun _ _ => rfl,?_,?_⟩
    · intro i k h x; exact congrArg iso (DirectLimit.of_f (f := F) (hij := h))
    · intro z
      obtain ⟨x,rfl⟩ := iso.surjective z
      obtain ⟨i,y,rfl⟩ := DirectLimit.exists_of x
      exact ⟨i,y,rfl⟩
  exact ⟨δ,hδ ▸ h⟩

end
end Square.ElementaryLimit
