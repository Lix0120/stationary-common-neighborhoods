import StationaryPH.Square.JensenTransition
import StationaryPH.Square.JensenThread

namespace Square.Jensen
open Set FirstOrder Forcing Forcing.SetFormula Extraction Cardinal
open scoped Ordinal
open Constructible (ordinal)
universe u
noncomputable section
variable {κ : Cardinal.{u}}
local notation "K" => κ.ord.toType
local notation "ord" => Ordinal.typein (α := K) (· < ·)

/-- The Shelah–Stanley argument for Jensen's hull rows. On Q the elementary
maps are the inverse collapses of the limit hulls. -/
theorem no_thread_of_witnessHulls (hr : κ.IsRegular) (hu : ℵ₀ < κ) (C : CoherentSequence K) (A Q : Set K)
    (hA : IsClub A) (regressive : ∀ a ∈ A, a ∉ Q → typeLT (C.row a) < ord a)
    (B : ZFSet.{u}) (hB : B ⊆ ordinal κ.ord) (φ : predicateLanguage.Sentence)
    (global : ∀ D ∈ Constructible.universeL, D ⊆ ordinal κ.ord → Point (level κ.ord) B D ⊨ φ)
    (rows : ∀ a ∈ Q, ∃ β : Ordinal.{u}, WitnessHulls φ B (ord a) β ∧
      ∀ x ∈ C.row a, ord x ∈ Hull.row β (ord a) (seeds B (ord a))) :
    ¬ ∃ T, IsThread C T := by
  classical
  let I := C.Tree Q
  let β (a : I) := (rows a.val a.property).choose
  have st (a : I) : WitnessHulls φ B (ord a.val) (β a) := (rows a.val a.property).choose_spec.1
  have strict {a b : I} (h : a ≤ b) (hn : a ≠ b) :
      ord a.val < ord b.val ∧ Square.Acc (Hull.row (β b) (ord b.val) (seeds B (ord b.val))) (ord a.val) := by
    have eq {a b : I} (he : a.val = b.val) : a = b := by cases a; cases b; congr
    obtain ⟨lt,acc⟩ := h.resolve_left (fun he => hn (eq he))
    obtain ⟨z,hz⟩ := acc.1
    refine ⟨(Ordinal.typein_lt_typein _).2 lt,⟨ord z,(Ordinal.typein_lt_typein _).2 hz⟩,fun ξ hξ => ?_⟩
    obtain ⟨x,hx⟩ := Ordinal.typein_surj (α := K) (· < ·) (hξ.trans (Ordinal.typein_lt_type _ _))
    obtain ⟨y,hy,hxy,hya⟩ := acc.2 x ((Ordinal.typein_lt_typein _).1 (hx.symm ▸ hξ))
    exact ⟨ord y,(rows b.val b.property).choose_spec.2 y hy,hx ▸ (Ordinal.typein_lt_typein _).2 hxy,
      (Ordinal.typein_lt_typein _).2 hya⟩
  let f (a b : I) (h : a ≤ b) : (level (β a)).toSet ↪ₑ[setLanguage] (level (β b)).toSet :=
    if e : a = b then e ▸ Language.ElementaryEmbedding.refl setLanguage _ else
      (WitnessHulls.exists_transition (st a) (st b) (strict h e).1 (strict h e).2).choose
  have fself (a : I) : f a a le_rfl = Language.ElementaryEmbedding.refl setLanguage _ := by simp [f]
  have tr {a b : I} (h : a ≤ b) (e : a ≠ b) : WitnessHulls.IsTransition (st a) (st b) (f a b h) := by
    simp only [f,dif_neg e]; exact (WitnessHulls.exists_transition (st a) (st b) (strict h e).1 (strict h e).2).choose_spec
  letI ds : DirectedSystem (fun i : I => (level (β i)).toSet) (fun i k h => (f i k h).toEmbedding) := {
    map_self := fun {_} x => by rw [fself]; rfl
    map_map := fun {l k i} h g x => by
      by_cases e : i = k
      · subst k; rw [fself]; rfl
      by_cases e' : k = l
      · subst l; rw [fself]; rfl
      have ne : i ≠ l := fun he => e (le_antisymm h (he ▸ g))
      have eq := ((tr g e').comp (tr h e)).unique (tr (h.trans g) ne)
      exact congrArg (fun j : (level (β i)).toSet ↪ₑ[setLanguage] (level (β l)).toSet => j x) eq }
  apply no_thread_of_elementary_maps hr hu C A Q hA regressive β (fun i => (st i).witness.1) f B hB
    (fun i => (st i).witness.2.1) _ _ _ φ global
  · intro i
    obtain ⟨d,hd,hs,fail⟩ := (st i).witness.2.2.2
    exact ⟨⟨d,hd⟩,hs,fail⟩
  · intro i k h ξ hξ
    by_cases e : i = k
    · subst k; rw [fself]; rfl
    exact (tr h e).ord.fixes _ hξ
  · intro i k h
    by_cases e : i = k
    · subst k; rw [fself]; rfl
    exact (tr h e).ord.sends
  · intro i k h
    by_cases e : i = k
    · subst k; rw [fself]; rfl
    exact (tr h e).parameter

end
end Square.Jensen
