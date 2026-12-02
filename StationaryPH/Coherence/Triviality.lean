import StationaryPH.Coherence.Compactness
import StationaryPH.Coherence.Differential
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.ULift

namespace Coherence

open Set
universe u v w
variable {K : Type u} [LinearOrder K] {A : Type v} {B : Type w} {n : ℕ}

def Family.map (f : A → B) (Φ : Family K A n) : Family K B n := fun ξ s => f (Φ ξ s)

private theorem d_map [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (Φ : Family K A n) :
    d (Family.map f Φ) = Family.map f (d Φ) := by
  funext ξ s
  simp only [d, Family.map, map_sum, map_zsmul]

theorem d_sub [AddCommGroup A] (Φ Ψ : Family K A n) : d (Φ - Ψ) = d Φ - d Ψ := by
  funext ξ s
  simp only [d, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem ModFinite.symm {Φ Ψ : Family K A n} (h : ModFinite Φ Ψ) : ModFinite Ψ Φ := by
  intro s
  exact (h s).subset fun _ hx he => hx he.symm

theorem ModFinite.trans {Φ Ψ Θ : Family K A n} (h : ModFinite Φ Ψ) (h' : ModFinite Ψ Θ) :
    ModFinite Φ Θ := by
  intro s
  apply ((h s).union (h' s)).subset
  intro ξ hx
  by_cases he : row Φ s ξ = row Ψ s ξ
  · exact Or.inr (fun h => hx (he.trans h))
  · exact Or.inl he

private theorem ModFinite.map {Φ Ψ : Family K A n} (h : ModFinite Φ Ψ) (f : A → B) :
    ModFinite (Family.map f Φ) (Family.map f Ψ) :=
  fun s => (h s).subset fun _ hx he => hx (congrArg f he)

private def belowFace (s : Fin (n+1) ↪o K) (j : Fin (n+1)) (ξ : Below s) : Below (face s j) :=
  ⟨ξ.1, fun k => ξ.2 (j.succAbove k)⟩

/-- A coboundary preserves equality modulo finitely many coordinates in every row. -/
theorem ModFinite.coboundary [AddCommGroup A] {Φ Ψ : Family K A n} (h : ModFinite Φ Ψ) :
    ModFinite (d Φ) (d Ψ) := by
  intro s
  let E (j : Fin (n+1)) := belowFace s j ⁻¹' errors Φ Ψ (face s j)
  have hE (j) : (E j).Finite := by
    apply (h (face s j)).preimage
    intro ξ _ η _ he
    exact Subtype.ext (congrArg (fun x : Below (face s j) => x.val) he)
  apply (Set.finite_iUnion hE).subset
  intro ξ hξ
  by_contra hout
  apply hξ
  simp only [row, d]
  apply Finset.sum_congr rfl
  intro j _
  have hj : ξ ∉ E j := fun he => hout (mem_iUnion.mpr ⟨j,he⟩)
  have he : row Φ (face s j) (belowFace s j ξ) = row Ψ (face s j) (belowFace s j ξ) := not_ne_iff.mp hj
  exact congrArg (((-1 : ℤ)^j.val) • ·) he

private theorem quotient_bound [AddCommGroup A] [AddCommGroup B] (f : A →+ B) {N : ℕ}
    {Φ : Family K A (n+1)} {Ψ : Family K B n} (h : BoundedErrors N (d Ψ) (Family.map f Φ)) :
    BoundedErrors N (d (Family.map (QuotientAddGroup.mk' f.range) Ψ)) 0 := by
  rw [d_map]
  intro s
  apply le_trans _ (h s)
  apply encard_le_encard
  intro ξ hξ he
  apply hξ
  change QuotientAddGroup.mk' f.range (row (d Ψ) s ξ) = 0
  rw [he]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨row Φ s ξ,rfl⟩

/-- In degree one, a left inverse of the underlying injection suffices. -/
private theorem descend_one [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (hf : Function.Injective f)
    (Φ : Family K A 1) (Ψ : Family K B 0) (h : ModFinite (d Ψ) (Family.map f Φ)) :
    ∃ Ξ : Family K A 0, ModFinite Φ (d Ξ) := by
  let r := Function.invFun f
  refine ⟨Family.map r Ψ, ?_⟩
  intro s
  apply (h s).subset
  intro ξ hξ he
  apply hξ
  change (d Ψ) ξ.val (above s ξ) = f (row Φ s ξ) at he
  simp [d, Fin.sum_univ_succ] at he
  change row Φ s ξ = (d (Family.map r Ψ)) ξ.val (above s ξ)
  simp [d, Fin.sum_univ_succ, Family.map]
  rw [he]
  exact (Function.leftInverse_invFun hf _).symm

/-- Lift a primitive from `B / f(A)` and correct finitely many coordinates in each row. -/
private theorem descend_succ [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (hf : Function.Injective f)
    (Φ : Family K A (n+2)) (Ψ : Family K B (n+1)) (h : ModFinite (d Ψ) (Family.map f Φ))
    (Θ : Family K (B ⧸ f.range) n)
    (hΘ : ModFinite (Family.map (QuotientAddGroup.mk' f.range) Ψ) (d Θ)) :
    ∃ Ξ : Family K A (n+1), ModFinite Φ (d Ξ) := by
  let q := QuotientAddGroup.mk' f.range
  let Θ' := Family.map (Function.invFun q) Θ
  have hΘ' : Family.map q Θ' = Θ := by
    funext ξ s
    exact Function.rightInverse_invFun (QuotientAddGroup.mk'_surjective _) _
  have hlift : Family.map q (d Θ') = d Θ := by rw [← d_map, hΘ']
  let χ := Ψ - d Θ'
  let Ξ := Family.map (Function.invFun f) χ
  have hχ : ModFinite (Family.map f Ξ) χ := by
    intro s
    apply (hΘ s).subset
    intro ξ herr he
    apply herr
    change f (Function.invFun f (row χ s ξ)) = row χ s ξ
    apply Function.invFun_eq
    change row χ s ξ ∈ f.range
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change q (row Ψ s ξ - row (d Θ') s ξ) = 0
    rw [map_sub, sub_eq_zero]
    exact he.trans (congrArg (fun φ => row φ s ξ) hlift).symm
  have hdχ : d χ = d Ψ := by simp only [χ, d_sub, d_d, sub_zero]
  have hΞ := hχ.coboundary
  rw [d_map, hdχ] at hΞ
  have hh := (hΞ.trans h).symm
  exact ⟨Ξ, fun s => (hh s).subset fun _ herr he => herr (hf he)⟩

private theorem trivial_large [Nonempty K] [NoMaxOrder K] (n : ℕ) :
    ∀ (B : Type (max u v)) [AddCommGroup B] {N : ℕ} (Φ : Family K B (n+1)),
      BoundedErrors N (d Φ) 0 → ∃ Ξ : Family K B n, ModFinite Φ (d Ξ) := by
  induction n with
  | zero =>
    intro B _ N Φ hΦ
    obtain ⟨U, Ψ, hΨ⟩ := exists_ultrapower_primitive Φ hΦ
    let f : B →+ Filter.Germ (U : Filter K) B := germConst U
    exact descend_one f (germConst_injective (A := B) U) Φ Ψ hΨ.modFinite
  | succ n ih =>
    intro B _ N Φ hΦ
    obtain ⟨U, Ψ, hΨ⟩ := exists_ultrapower_primitive Φ hΦ
    let f : B →+ Filter.Germ (U : Filter K) B := germConst U
    obtain ⟨Θ,hΘ⟩ := ih _ (Family.map (QuotientAddGroup.mk' f.range) Ψ) (quotient_bound f hΨ)
    exact descend_succ f (germConst_injective U) Φ Ψ hΨ.modFinite Θ hΘ

/-- Lemma 6.5. A uniform finite bound on the error of a coboundary gives a primitive
modulo finite sets in every positive degree. -/
theorem trivial_of_bounded_errors [Nonempty K] [NoMaxOrder K] [AddCommGroup A] {N : ℕ}
    (Φ : Family K A (n+1)) (hΦ : BoundedErrors N (d Φ) 0) :
    ∃ Ψ : Family K A n, ModFinite Φ (d Ψ) := by
  let e : ULift.{u} A ≃+ A := AddEquiv.ulift
  let Φ' := Family.map e.symm.toAddMonoidHom Φ
  have hΦ' : BoundedErrors N (d Φ') 0 := by
    dsimp only [Φ']
    rw [d_map e.symm.toAddMonoidHom]
    intro s
    apply le_trans _ (hΦ s)
    apply encard_le_encard
    intro ξ herr he
    apply herr
    change e.symm (row (d Φ) s ξ) = 0
    change row (d Φ) s ξ = 0 at he
    rw [he,e.symm.map_zero]
  obtain ⟨Ψ,hΨ⟩ := trivial_large n (ULift.{u} A) Φ' hΦ'
  refine ⟨Family.map e.toAddMonoidHom Ψ, ?_⟩
  rw [d_map e.toAddMonoidHom]
  exact hΨ.map e

end Coherence
