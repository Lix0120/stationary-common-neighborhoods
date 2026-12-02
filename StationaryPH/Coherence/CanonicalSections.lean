import StationaryPH.Coherence.Cech
import StationaryPH.Coherence.OrdinalSections

namespace Coherence.CanonicalSections
open Set Order Chains OrdinalSections FreeAbelianGroup
universe u v
noncomputable section
variable {K : Type u} [LinearOrder K] [OrderBot K] [WellFoundedLT K] [SuccOrder K] [NoMaxOrder K]
    [TopologicalSpace K] [OrderTopology K] {A : Type v} [AddCommGroup A] {n : ℕ}

/-- Locally constant rows on K. For each tuple of compact initial intervals, the cochain value is the restriction of its row to the intersection. -/
abbrev Rows (K : Type u) [TopologicalSpace K] (A : Type v) (m : ℕ) :=
  Raw K m → LocallyConstant K A

def cob (φ : Rows K A n) (s : Raw K (n+1)) (x : K) : A :=
  ∑ j, (-1 : ℤ)^j.val • φ (erase s j) x

def Closed (φ : Rows K A n) := ∀ s : Raw K (n+1), ∀ x : K, (∀ j, x ≤ s j) → cob φ s x = 0

def jumpFamily (φ : Rows K A n) : Family K A n :=
  fun x s => φ (fun j => (s j).1) (succ x) - φ (fun j => (s j).1) x

omit [NoMaxOrder K] in
theorem jumpFamily_finite (φ : Rows K A (n+1)) : ModFinite (jumpFamily φ) 0 := by
  intro s
  let f := φ s
  refine ((finite_jumps f f.isLocallyConstant (s 0)).preimage
    (f := (Subtype.val : Below s → K)) Subtype.val_injective.injOn).subset ?_
  intro x hx; exact ⟨x.2 0,sub_ne_zero.1 hx⟩

omit [OrderBot K] [WellFoundedLT K] [NoMaxOrder K] [OrderTopology K] in
theorem jumpFamily_closed (φ : Rows K A n) (hφ : Closed φ) : d (jumpFamily φ) = 0 := by
  funext x s
  let t : Raw K (n+1) := fun j => (s j).1
  change (∑ j : Fin (n+1), (-1 : ℤ)^j.val • (φ (erase t j) (succ x) - φ (erase t j) x)) = 0
  simp only [smul_sub,Finset.sum_sub_distrib]
  exact sub_eq_zero.2 ((hφ t (succ x) (fun j => succ_le_of_lt (s j).2)).trans
    (hφ t x (fun j => (s j).2.le)).symm)

private def prepend (b : K) (s : Raw K n) : Raw K (n+1) := Fin.cons b s

omit [LinearOrder K] [OrderBot K] [WellFoundedLT K] [SuccOrder K] [NoMaxOrder K] [TopologicalSpace K] [OrderTopology K] in
private theorem erase_prepend_zero (b : K) (s : Raw K n) : erase (prepend b s) 0 = s := by
  funext j; simp [erase,prepend,Fin.zero_succAbove]

omit [LinearOrder K] [OrderBot K] [WellFoundedLT K] [SuccOrder K] [NoMaxOrder K] [TopologicalSpace K] [OrderTopology K] in
private theorem erase_prepend_succ (b : K) (s : Raw K (n+1)) (j : Fin (n+1)) :
    erase (prepend b s) j.succ = prepend b (erase s j) := by
  funext k
  induction k using Fin.cases with
  | zero => simp [erase,prepend,Fin.succ_succAbove_zero]
  | succ k => simp [erase,prepend,Fin.succ_succAbove_succ]

omit [WellFoundedLT K] [SuccOrder K] [NoMaxOrder K] [OrderTopology K] in
theorem constantPrimitive (φ : Rows K A (n+1)) (hφ : Closed φ) (s : Raw K (n+1)) :
    (∑ j : Fin (n+1), (-1 : ℤ)^j.val • φ (prepend ⊥ (erase s j)) ⊥) = φ s ⊥ := by
  have h := hφ (prepend ⊥ s) ⊥ (fun _ => bot_le)
  rw [cob,Fin.sum_univ_succ] at h
  simp only [erase_prepend_zero,erase_prepend_succ,Fin.val_zero,pow_zero,
    one_zsmul,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,Finset.sum_neg_distrib] at h
  rw [← sub_eq_add_neg] at h
  exact (sub_eq_zero.1 h).symm

private def rowCoefficients (Ψ : Cech.cochains K A n) (s : Fin (n+1) ↪o K) : Iio (s 0) →₀ A :=
  Finsupp.ofSupportFinite (fun x => value Ψ.val x.1 s)
    ((rawSupport_finite Ψ.val Ψ.prop s).preimage (f := (Subtype.val : Iio (s 0) → K)) Subtype.val_injective.injOn)

private def fromCoefficients (φ : Rows K A (n+2)) (Ψ : Cech.cochains K A n)
    (s : Fin (n+1) ↪o K) : LocallyConstant K A :=
  extendSection (s 0) ((sectionEquiv (s 0)).symm (φ (prepend ⊥ s) ⊥,rowCoefficients Ψ s))

omit [NoMaxOrder K] in
private theorem fromCoefficients_bot (φ : Rows K A (n+2)) (Ψ : Cech.cochains K A n)
    (s : Fin (n+1) ↪o K) : fromCoefficients φ Ψ s ⊥ = φ (prepend ⊥ s) ⊥ := by
  unfold fromCoefficients
  rw [extendSection_of_le _ _ bot_le]
  exact congrArg Prod.fst ((sectionEquiv (s 0)).apply_symm_apply _)

omit [NoMaxOrder K] in
private theorem fromCoefficients_jump (φ : Rows K A (n+2)) (Ψ : Cech.cochains K A n)
    (s : Fin (n+1) ↪o K) (x : K) (hx : x < s 0) :
    fromCoefficients φ Ψ s (succ x) - fromCoefficients φ Ψ s x = value Ψ.val x s := by
  unfold fromCoefficients
  rw [extendSection_of_le _ _ (succ_le_of_lt hx),extendSection_of_le _ _ hx.le]
  exact congrArg (fun p : A × (Iio (s 0) →₀ A) => p.2 ⟨x,hx⟩) ((sectionEquiv (s 0)).apply_symm_apply _)

private def evalAt (x : K) : LocallyConstant K A →+ A :=
  (Pi.evalAddMonoidHom _ x).comp LocallyConstant.coeFnAddMonoidHom

/-- The Čech cocycle has a locally constant primitive on the ordered tuples of compact initial intervals. -/
theorem orderedPrimitive (hPH : Partition.PH K (n+1) ℕ) (φ : Rows K A (n+2)) (hφ : Closed φ) :
    ∃ ψ : (Fin (n+1) ↪o K) → LocallyConstant K A, ∀ s : Fin (n+2) ↪o K, ∀ x ≤ s 0,
      (∑ j : Fin (n+2), (-1 : ℤ)^j.val • ψ (face s j) x) = φ s x := by
  classical
  let z : Cech.cocycles K A (n+1) := ⟨⟨jumpFamily φ,jumpFamily_finite φ⟩,Subtype.ext (jumpFamily_closed φ hφ)⟩
  obtain ⟨Ψ,hΨ⟩ := (QuotientAddGroup.eq_zero_iff z).1 ((Cech.subsingleton_of_ph (A := A) hPH).elim (z : Cech.cohomology K A (n+1)) 0)
  have eq : d Ψ.val = jumpFamily φ := congrArg (fun a : Cech.cocycles K A (n+1) => a.val.val) hΨ
  let ψ := fromCoefficients φ Ψ
  refine ⟨ψ,fun s x hx => ?_⟩
  let g : LocallyConstant K A := (∑ j : Fin (n+2), (-1 : ℤ)^j.val • ψ (face s j)) - φ s
  have gval (y : K) : g y = (∑ j : Fin (n+2), (-1 : ℤ)^j.val • ψ (face s j) y) - φ s y := by
    change (evalAt (A := A) y) g = _
    dsimp only [g]
    rw [map_sub,map_sum]; simp only [map_zsmul]; rfl
  have g₀ : g ⊥ = 0 := by
    rw [gval,sub_eq_zero]
    simpa only [ψ,fromCoefficients_bot] using constantPrimitive φ hφ s
  let G : LocallyConstant (Iic (s 0)) A := g.comap ⟨Subtype.val,continuous_subtype_val⟩
  have hj (y : Iio (s 0)) : jump G y = 0 := by
    change g (succ y.1) - g y.1 = 0
    rw [gval,gval]
    have he := congrFun (congrFun eq y.1) (above s ⟨y.1,fun j => y.2.trans_le (s.monotone (Fin.zero_le j))⟩)
    have e : (∑ j : Fin (n+2), (-1 : ℤ)^j.val • (ψ (face s j) (succ y.1) - ψ (face s j) y.1)) =
        φ s (succ y.1) - φ s y.1 := by
      apply Eq.trans _ he
      apply Finset.sum_congr rfl; intro j _
      apply congrArg ((-1 : ℤ)^j.val • ·)
      rw [show ψ (face s j) (succ y.1) - ψ (face s j) y.1 = _ from fromCoefficients_jump φ Ψ _ _ (y.2.trans_le (s.monotone (Fin.zero_le _)))]
      exact value_embedding Ψ.val y.1 (face (above s ⟨y.1,fun j => y.2.trans_le (s.monotone (Fin.zero_le j))⟩) j)
    simp only [smul_sub,Finset.sum_sub_distrib] at e
    rw [sub_sub_sub_comm,sub_eq_zero]
    exact e
  have hz := (constant_of_zero_jumps G hj x hx).trans g₀
  exact sub_eq_zero.1 ((gval x).symm.trans hz)

end
end Coherence.CanonicalSections
