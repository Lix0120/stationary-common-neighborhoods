import StationaryPH.Coherence.JumpClass

namespace Coherence.CoverCech
open Set Order OrdinalCovers CanonicalSections OrdinalSections Chains FreeAbelianGroup
universe u v
noncomputable section
variable {K : Type u} [LinearOrder K] [OrderBot K] [WellFoundedLT K] [SuccOrder K] [NoMaxOrder K]
    [TopologicalSpace K] [OrderTopology K] {A : Type v} [AddCommGroup A] {n : ℕ}

/-- The canonical open cover by compact initial intervals. -/
def initialCover (K : Type u) [LinearOrder K] [SuccOrder K] [NoMaxOrder K] [TopologicalSpace K] [OrderTopology K] :
    Cover K K where
  obj b := Iic b
  isOpen := isOpen_initial
  covers x := ⟨x,le_rfl⟩

private def jumpRow (z : Cech.cochains K A n) (s : Raw K (n+1)) : Iio (low s) →₀ A :=
  Finsupp.ofSupportFinite (fun x => evaluate z.val x.1 (subdivision label _ (of s)))
    ((evaluate_finite z.val z.prop _).preimage (f := (Subtype.val : Iio (low s) → K)) Subtype.val_injective.injOn)

def integral (z : Cech.cochains K A n) (s : Raw K (n+1)) : LocallyConstant K A :=
  extendSection (low s) ((sectionEquiv (low s)).symm (0,jumpRow z s))

omit [NoMaxOrder K] in
theorem integral_bot (z : Cech.cochains K A n) (s : Raw K (n+1)) : integral z s ⊥ = 0 := by
  unfold integral; rw [extendSection_of_le _ _ bot_le]
  exact congrArg Prod.fst ((sectionEquiv _).apply_symm_apply _)

omit [NoMaxOrder K] in
theorem integral_jump (z : Cech.cochains K A n) (s : Raw K (n+1)) (x : K) (h : ∀ j, x < s j) :
    integral z s (succ x) - integral z s x = evaluate z.val x (subdivision label _ (of s)) := by
  have hx : x < low s := (Finset.lt_inf'_iff _).2 (fun j _ => h j)
  unfold integral; rw [extendSection_of_le _ _ (succ_le_of_lt hx),extendSection_of_le _ _ hx.le]
  exact congrArg (fun p : A × (Iio (low s) →₀ A) => p.2 ⟨x,hx⟩) ((sectionEquiv _).apply_symm_apply _)

omit [WellFoundedLT K] [TopologicalSpace K] [OrderTopology K] in
private theorem subd_boundary (z : Cech.cochains K A n) (s : Raw K (n+2)) (x : K) (h : ∀ j, x < s j) :
    (∑ j : Fin (n+2), (-1 : ℤ)^j.val • evaluate z.val x (subdivision label _ (of (erase s j)))) =
      evaluate (d z.val) x (subdivision label _ (of s)) := by
  have hc : span (increasing (succ x) (label s)) ≤
      (((evaluate z.val x).comp (boundary (n+1))) - evaluate (d z.val) x).ker := by
    apply span_le; intro t ht
    change evaluate z.val x (boundary _ (of t)) - evaluate (d z.val) x (of t) = 0
    rw [sub_eq_zero,evaluate_of]
    exact evaluate_boundary z.val x t ht.1.monotone (fun j => (lt_succ _).trans_le (ht.2 j).1)
  have H := hc (subdivision_span _ s (succ x) (fun j => succ_le_of_lt (h j)))
  change evaluate z.val x (boundary _ (subdivision label _ (of s))) - evaluate (d z.val) x (subdivision label _ (of s)) = 0 at H
  rw [sub_eq_zero,boundary_subdivision,boundary_of,map_sum,map_sum] at H
  simpa only [map_zsmul] using H

omit [NoMaxOrder K] in
theorem eq_on_initial {b : K} (f g : LocallyConstant K A) (h0 : f ⊥ = g ⊥)
    (h : ∀ y < b, f (succ y) - f y = g (succ y) - g y) (x : K) (hx : x ≤ b) : f x = g x := by
  let Z : LocallyConstant (Iic b) A := (f-g).comap ⟨Subtype.val,continuous_subtype_val⟩
  have hj (y : Iio b) : jump Z y = 0 := by
    change (f (succ y.1) - g (succ y.1)) - (f y.1 - g y.1) = 0
    rw [sub_sub_sub_comm,sub_eq_zero]; exact h y.1 y.2
  have e := constant_of_zero_jumps Z hj x hx
  change f x - g x = f ⊥ - g ⊥ at e
  rwa [h0,sub_self,sub_eq_zero] at e

private def evalPoint (x : K) : LocallyConstant K A →+ A :=
  (Pi.evalAddMonoidHom _ x).comp LocallyConstant.coeFnAddMonoidHom

theorem integral_cob (z : Cech.cochains K A n) (s : Raw K (n+2)) (x : K) (hx : domain x s) :
    cob (integral z) s x = integral (Cech.differential n z) s x := by
  let L : LocallyConstant K A := ∑ j : Fin (n+2), (-1 : ℤ)^j.val • integral z (erase s j)
  have Lval (x : K) : L x = cob (integral z) s x := by
    change evalPoint x L = _; dsimp only [L]; rw [map_sum]; simp only [map_zsmul]; rfl
  rw [← Lval]
  refine eq_on_initial (b := low s) _ _ ?_ ?_ x ((Finset.le_inf'_iff _ s).2 (fun j _ => hx j))
  · simp only [Lval,cob,integral_bot,smul_zero,Finset.sum_const_zero]
  · intro y hy
    have h (j) := hy.trans_le (low_le s j)
    rw [Lval,Lval,integral_jump _ _ _ h]
    change (∑ j : Fin (n+2), (-1 : ℤ)^j.val • integral z (erase s j) (succ y)) -
      (∑ j : Fin (n+2), (-1 : ℤ)^j.val • integral z (erase s j) y) = _
    rw [← Finset.sum_sub_distrib]
    apply Eq.trans _ (subd_boundary z s y h)
    apply Finset.sum_congr rfl; intro j _; rw [← smul_sub]
    exact congrArg ((-1 : ℤ)^j.val • ·) (integral_jump z _ _ (fun k => h (j.succAbove k)))

def integralCochain (z : Cech.cochains K A n) : Cochains (initialCover K) A (n+1) := fun s =>
  (integral z s).comap ⟨Subtype.val,continuous_subtype_val⟩

theorem integralCochain_d (z : Cech.cochains K A n) : differential (integralCochain z) = integralCochain (Cech.differential n z) := by
  funext s; ext x; rw [differential_apply]
  exact integral_cob z s x.1 x.2

theorem integralCochain_zero : integralCochain (0 : Cech.cochains K A n) = 0 := by
  funext s; ext x
  apply eq_on_initial (b := low s) (integral 0 s) (0 : LocallyConstant K A) (integral_bot _ _) _ x.1
    ((Finset.le_inf'_iff _ s).2 (fun j _ => x.2 j))
  intro y hy; rw [integral_jump _ _ _ (fun j => hy.trans_le (low_le s j))]
  change evaluate (0 : Family K A (n+1)) y _ = 0 - 0
  have hz : evaluate (0 : Family K A (n+1)) y = 0 := by
    apply FreeAbelianGroup.lift.ext; intro t; simp [value]
  rw [hz,AddMonoidHom.zero_apply,sub_self]

theorem integralCochain_add (z w : Cech.cochains K A n) : integralCochain (z+w) = integralCochain z + integralCochain w := by
  funext s; ext x
  apply eq_on_initial (b := low s) (integral (z+w) s) (integral z s + integral w s) _ _ x.1
    ((Finset.le_inf'_iff _ s).2 (fun j _ => x.2 j))
  · simp only [LocallyConstant.add_apply,integral_bot,zero_add]
  · intro y hy
    have h (j) := hy.trans_le (low_le s j)
    rw [integral_jump _ _ _ h,LocallyConstant.add_apply,LocallyConstant.add_apply,add_sub_add_comm,
      integral_jump _ _ _ h,integral_jump _ _ _ h]
    have eq : evaluate (z+w).val y = evaluate z.val y + evaluate w.val y := by
      apply FreeAbelianGroup.lift.ext; intro t
      simp only [evaluate_of,AddMonoidHom.add_apply]
      unfold value; split_ifs <;> simp
    exact DFunLike.congr_fun eq _

end
end Coherence.CoverCech
