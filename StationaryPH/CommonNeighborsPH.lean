import StationaryPH.Stationary
import StationaryPH.Partition.Basic
import Mathlib.Data.Fin.VecNotation

namespace Partition

open Set Cardinal Extraction

universe u v

variable {P : Type u} {C : Type v}

/-- The singleton and two-coordinate values of a witness for `PH₁`. -/
private theorem ph_one_of_pair_values [Preorder P] [Nonempty P]
    (d : (Fin 2 → P) → C) (b : P → P) (g : P → P → P) (i : C)
    (hb : ∀ a, a ≤ b a)
    (hg : ∀ a a', b a ≤ g a a' ∧ b a' ≤ g a a' ∧
      d ![b a, g a a'] = i ∧ d ![b a', g a a'] = i) :
    ∃ F : Tuple P 2 → P, Cofinal F ∧ ∀ f : Flag P 2, d (fun j => F (f.face j)) = i := by
  let G : List P → P
    | [a] => b a
    | [a, a'] => g a a'
    | _ => Classical.arbitrary P
  refine ⟨fun s => G s.val, ⟨fun a => hb a, ?_⟩, ?_⟩
  · intro s t hst
    change G s.val ≤ G t.val
    rcases hst.length_le.lt_or_eq with hlt | heq
    · have hs₁ : s.val.length = 1 := by have := s.pos; have := t.le; omega
      have ht₂ : t.val.length = 2 := by have := t.le; omega
      obtain ⟨p, hs⟩ := List.length_eq_one.mp hs₁
      obtain ⟨a, a', ht⟩ := List.length_eq_two.mp ht₂
      rw [hs, ht] at hst ⊢
      rcases (by simpa using hst : p = a ∨ p = a') with rfl | rfl
      · exact (hg _ _).1
      · exact (hg _ _).2.1
    · rw [hst.eq_of_length heq]
  · intro f
    obtain ⟨p, hp⟩ := List.length_eq_one.mp (f.length_eq 0)
    obtain ⟨a, a', ha⟩ := List.length_eq_two.mp (f.length_eq 1)
    have sub := f.sub 0 1 (by decide)
    rw [hp, ha] at sub
    have heq : (fun j => G (f.face j).val) = ![b p, g a a'] := by
      funext j
      refine (Fin.forall_fin_two (p := fun j => G (f.face j).val = ![b p, g a a'] j)).mpr ⟨?_, ?_⟩ j
      · rw [hp]; rfl
      · rw [ha]; rfl
    change d (fun j => G (f.face j).val) = i
    rw [heq]
    rcases (by simpa using sub : p = a ∨ p = a') with rfl | rfl
    · exact (hg _ _).2.2.1
    · exact (hg _ _).2.2.2

/-- Proposition 6.1, with strict unboundedness and condition (6.1). -/
theorem ph_one_of_common_neighbors [LinearOrder P] [Nonempty P]
    (h : ∀ c : PairColoring P C, ∃ (X : Set P) (i : C),
      (∀ a, ∃ b ∈ X, a < b) ∧ ∀ a ∈ X, ∀ b ∈ X, a < b →
        ∃ z, b < z ∧ z ∈ neighbors c i a ∧ z ∈ neighbors c i b) :
    PH P 1 C := by
  classical
  intro d
  let c : PairColoring P C := fun p =>
    Sym2.lift ⟨fun x y => d ![min x y, max x y], fun x y => by dsimp only; rw [min_comm x y, max_comm x y]⟩ p.1
  obtain ⟨X, i, hX, hpair⟩ := h c
  choose b hb hle using hX
  have hd {x z : P} (hx : x < z) (hz : z ∈ neighbors c i x) : d ![x,z] = i := by
    obtain ⟨_, he⟩ := hz
    change d ![min x z, max x z] = i at he
    simpa [min_eq_left hx.le, max_eq_right hx.le] using he
  have hordered {x y : P} (hx : x ∈ X) (hy : y ∈ X) (hxy : x < y) :
      ∃ z, x ≤ z ∧ y ≤ z ∧ d ![x,z] = i ∧ d ![y,z] = i := by
    obtain ⟨z, hz, hxz, hyz⟩ := hpair x hx y hy hxy
    exact ⟨z, (hxy.trans hz).le, hz.le, hd (hxy.trans hz) hxz, hd hz hyz⟩
  have hg (a a' : P) : ∃ z, b a ≤ z ∧ b a' ≤ z ∧
      d ![b a,z] = i ∧ d ![b a',z] = i := by
    rcases lt_trichotomy (b a) (b a') with hlt | heq | hgt
    · exact hordered (hb a) (hb a') hlt
    · let y := b (b a)
      have hy := hb (b a)
      have hby := hle (b a)
      obtain ⟨z, hz, _, hcolor, _⟩ := hordered (hb a) hy hby
      exact ⟨z, hz, heq ▸ hz, hcolor, heq ▸ hcolor⟩
    · obtain ⟨z, hz', hz, hc', hc⟩ := hordered (hb a') (hb a) hgt
      exact ⟨z, hz, hz', hc, hc'⟩
  choose g hg using hg
  obtain ⟨F, hF, hconst⟩ := ph_one_of_pair_values d b g i (fun a => (hle a).le) hg
  exact ⟨F, hF, i, hconst⟩

private theorem unbounded_of_mk_eq {κ : Cardinal.{u}} (hu : ℵ₀ < κ)
    {X : Set κ.ord.toType} (hX : #X = κ) : ∀ a, ∃ b ∈ X, a < b := by
  intro a
  by_contra! hn
  exact ((mk_le_mk_of_subset (show X ⊆ Iic a from hn)).trans_lt (Extraction.mk_Iic_lt hu a)).ne hX

/-- The finite common-neighborhood implication in Proposition 6.1. -/
theorem ph_one_of_fcn {κ : Cardinal.{u}} (hu : ℵ₀ < κ)
    (h : ∀ c : PairColoring κ.ord.toType C, ∃ (X : Set κ.ord.toType) (i : C),
      ∀ F : Finset κ.ord.toType, ↑F ⊆ X → #(gamma c i X F) = κ) :
    PH κ.ord.toType 1 C := by
  classical
  haveI : Infinite κ.ord.toType := Cardinal.infinite_iff.mpr (by simpa using hu.le)
  apply ph_one_of_common_neighbors
  intro c
  obtain ⟨X, i, hΓ⟩ := h c
  have hX : #X = κ := by simpa using hΓ ∅ (by simp)
  refine ⟨X, i, unbounded_of_mk_eq hu hX, ?_⟩
  intro a ha b hb _
  obtain ⟨z, hz, hz'⟩ := unbounded_of_mk_eq hu (hΓ {a,b} (by intro y hy; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl <;> assumption)) b
  exact ⟨z, hz', hz.2 a (by simp), hz.2 b (by simp)⟩

/-- Corollary 6.2. At stage `t`, condition (1.1) applies to all earlier vertices. -/
theorem ph_one_of_stationary_pattern {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hu : ℵ₀ < κ)
    (h : ∀ c : PairColoring κ.ord.toType C, ∃ (B : Set κ.ord.toType) (i : C),
      StationaryPattern c i B) : PH κ.ord.toType 1 C := by
  classical
  haveI : Infinite κ.ord.toType := Cardinal.infinite_iff.mpr (by simpa using hu.le)
  apply ph_one_of_common_neighbors
  intro c
  obtain ⟨B, i, hB⟩ := h c
  let K := κ.ord.toType
  have step (t : K) (v : Iio t → K) : ∃ z ∈ B, t < z ∧
      (∀ j, v j < z) ∧ ∀ j, v j ∈ B → Stationary (gamma c i B {v j,z}) := by
    let F := range v ∩ B
    have hs := mk_range_le (f := v) |>.trans_lt (mk_Iio_ord_toType t)
    have hF : #F < κ := (mk_le_mk_of_subset inter_subset_left).trans_lt hs
    obtain ⟨p, hp⟩ := exists_strict_bound hκ hs
    obtain ⟨z, hz, htz⟩ := (hB F inter_subset_right hF).unbounded hu (max t p)
    exact ⟨z, hz.1, (le_max_left _ _).trans_lt htz,
      fun j => (hp _ (mem_range_self j)).trans ((le_max_right _ _).trans_lt htz),
      fun j hj => hz.2 _ ⟨mem_range_self j, hj⟩⟩
  let b : K → K := wellFounded_lt.fix fun t prev =>
    (step t (fun j : Iio t => prev j.1 j.2)).choose
  have hb (t : K) : b t ∈ B ∧ t < b t ∧ (∀ j : Iio t, b j.1 < b t) ∧
      ∀ j : Iio t, b j.1 ∈ B → Stationary (gamma c i B {b j.1, b t}) := by
    have heq : b t = (step t (fun j : Iio t => b j.1)).choose := WellFounded.fix_eq _ _ _
    rw [heq]
    exact (step t _).choose_spec
  have hmono : StrictMono b := fun j t hjt => (hb t).2.2.1 ⟨j,hjt⟩
  refine ⟨range b, i, fun a => ⟨b a, mem_range_self a, (hb a).2.1⟩, ?_⟩
  rintro _ ⟨j, rfl⟩ _ ⟨t, rfl⟩ hlt
  have hjt := hmono.lt_iff_lt.mp hlt
  obtain ⟨z, hz, htz⟩ := ((hb t).2.2.2 ⟨j,hjt⟩ (hb j).1).unbounded hu (b t)
  exact ⟨z, htz, hz.2 _ (by simp), hz.2 _ (by simp)⟩

end Partition
