import StationaryPH.Coherence.Partition

namespace Coherence.Cech
open Set FreeAbelianGroup Chains
universe u v
variable {K : Type u} [LinearOrder K] {A : Type v} [AddCommGroup A] {n : ℕ}
noncomputable section

/-- The n-cochains of the cover by open initial segments, with sections of finite support. -/
def cochains (K : Type u) [LinearOrder K] (A : Type v) [AddCommGroup A] (n : ℕ) :
    AddSubgroup (Family K A (n+1)) where
  carrier := {Φ | ModFinite Φ 0}
  zero_mem' s := by simp [errors]
  add_mem' := by
    intro Φ Ψ hΦ hΨ s
    apply ((hΦ s).union (hΨ s)).subset
    intro ξ hx
    by_contra h
    have hf : Φ ξ.1 (above s ξ) = 0 := not_ne_iff.1 (fun hh => h (Or.inl hh))
    have hg : Ψ ξ.1 (above s ξ) = 0 := not_ne_iff.1 (fun hh => h (Or.inr hh))
    exact hx (by simp [row,hf,hg])
  neg_mem' := by
    intro Φ hΦ s
    apply (hΦ s).subset
    intro ξ hx he
    change Φ ξ.1 (above s ξ) = 0 at he
    exact hx (by simp [row,he])

@[simp] theorem d_zero : d (0 : Family K A n) = 0 := by
  funext ξ s; simp [d]

def differential (n : ℕ) : cochains K A n →+ cochains K A (n+1) where
  toFun Φ := ⟨d Φ.1,by simpa only [d_zero] using Φ.2.coboundary⟩
  map_zero' := Subtype.ext d_zero
  map_add' Φ Ψ := Subtype.ext (by funext ξ s; simp [d,smul_add,Finset.sum_add_distrib])

def cocycles (K : Type u) [LinearOrder K] (A : Type v) [AddCommGroup A] (n : ℕ) :=
  (differential (K := K) (A := A) n).ker

def coboundary (n : ℕ) : cochains K A n →+ cocycles K A (n+1) :=
  (differential n).codRestrict _ fun Φ => Subtype.ext (d_d Φ.1)

/-- Čech cohomology of the initial-segment cover with the presheaf of finitely supported functions. -/
abbrev cohomology (K : Type u) [LinearOrder K] (A : Type v) [AddCommGroup A] : ℕ → Type (max u v)
  | 0 => cocycles K A 0
  | n + 1 => cocycles K A (n+1) ⧸ (coboundary (K := K) (A := A) n).range

private def prepend (b : K) (s : Raw K n) : Raw K (n+1) := Fin.cons b s

omit [LinearOrder K] in
private theorem erase_prepend_zero (b : K) (s : Raw K n) : erase (prepend b s) 0 = s := by
  funext j; simp [erase,prepend,Fin.zero_succAbove]

omit [LinearOrder K] in
private theorem erase_prepend_succ (b : K) (s : Raw K (n+1)) (j : Fin (n+1)) :
    erase (prepend b s) j.succ = prepend b (erase s j) := by
  funext k
  induction k using Fin.cases with
  | zero => simp [erase,prepend,Fin.succ_succAbove_zero]
  | succ k => simp [erase,prepend,Fin.succ_succAbove_succ]

/-- The augmented complex of unrestricted functions is exact. At coordinate ξ take
the cone from the least vertex above ξ. -/
theorem exists_primitive [NoMaxOrder K] [WellFoundedLT K] (Φ : Family K A (n+1)) (h : d Φ = 0) :
    ∃ Ψ : Family K A n, d Ψ = Φ := by
  classical
  let b (ξ : K) := wellFounded_lt.min (Ioi ξ) (exists_gt ξ)
  have hb (ξ) : ξ < b ξ := wellFounded_lt.min_mem _ _
  have least {ξ y : K} (hy : ξ < y) : b ξ ≤ y := wellFounded_lt.min_le (s := Ioi ξ) hy
  let Ψ : Family K A n := fun ξ s => value Φ ξ (prepend (b ξ) (fun j => (s j).1))
  refine ⟨Ψ,?_⟩
  funext ξ t
  let s : Raw K (n+1) := fun j => (t j).1
  let z := prepend (b ξ) s
  have hm : Monotone z := by
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact least (t j).2
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (not_le_of_gt (Fin.succ_pos i) hij).elim
      | succ j => exact t.monotone (Fin.succ_le_succ_iff.1 hij)
  have hz (j) : ξ < z j := Fin.cases (hb ξ) (fun j => (t j).2) j
  have val : value (d Φ) ξ z = 0 := by rw [h]; simp [value]
  have eqn := (evaluate_boundary Φ ξ z hm hz).trans val
  rw [boundary_of,map_sum,Fin.sum_univ_succ] at eqn
  simp only [map_zsmul,evaluate_of,z,erase_prepend_zero,erase_prepend_succ,Fin.val_zero,pow_zero,
    one_zsmul,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,map_neg,Finset.sum_neg_distrib] at eqn
  rw [← sub_eq_add_neg] at eqn
  exact (sub_eq_zero.1 eqn).symm.trans (value_embedding Φ ξ t)

private theorem modFinite_sub_iff (Φ Ψ : Family K A n) :
    ModFinite (Φ - Ψ) 0 ↔ ModFinite Φ Ψ := by
  simp only [ModFinite,errors,row,Pi.sub_apply,Pi.zero_apply,ne_eq,sub_eq_zero]

/-- The group of coherent n-families. -/
def coherent (K : Type u) [LinearOrder K] (A : Type v) [AddCommGroup A] (n : ℕ) :
    AddSubgroup (Family K A n) :=
  (cochains K A n).comap
    { toFun := d, map_zero' := d_zero, map_add' := fun Φ Ψ => by
        funext ξ s; simp [d,smul_add,Finset.sum_add_distrib] }

/-- A coherent family represents the class of its finite-support coboundary. -/
def classHom (n : ℕ) : coherent K A (n+1) →+ cohomology K A (n+1) := by
  let lift : coherent K A (n+1) →+ cocycles K A (n+1) :=
    { toFun := fun Φ => ⟨⟨d Φ.1,Φ.2⟩,Subtype.ext (d_d Φ.1)⟩
      map_zero' := Subtype.ext (Subtype.ext d_zero)
      map_add' := fun Φ Ψ => Subtype.ext (Subtype.ext (by funext ξ s; simp [d,smul_add,Finset.sum_add_distrib])) }
  exact (QuotientAddGroup.mk' _).comp lift

theorem classHom_surjective [NoMaxOrder K] [WellFoundedLT K] :
    Function.Surjective (classHom (K := K) (A := A) n) := by
  intro x
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary (K := K) (A := A) n).range x
  have dz : d z.val.val = 0 := congrArg Subtype.val z.prop
  obtain ⟨Φ,hΦ⟩ := exists_primitive z.val.val dz
  refine ⟨⟨Φ,show ModFinite (d Φ) 0 from hΦ.symm ▸ z.val.prop⟩,?_⟩
  exact congrArg (QuotientAddGroup.mk' (coboundary (K := K) (A := A) n).range) (Subtype.ext (Subtype.ext hΦ))

theorem class_eq_zero_iff [NoMaxOrder K] [WellFoundedLT K] (Φ : coherent K A (n+1)) :
    classHom n Φ = 0 ↔ ∃ Ψ : Family K A n, ModFinite Φ.1 (d Ψ) := by
  let z : cocycles K A (n+1) := ⟨⟨d Φ.1,Φ.2⟩,Subtype.ext (d_d Φ.1)⟩
  change (z : cohomology K A (n+1)) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨f,hf⟩
    have de : d f.val = d Φ.1 := congrArg (fun a : cocycles K A (n+1) => a.val.val) hf
    obtain ⟨Ψ,hΨ⟩ := exists_primitive (Φ.1 - f.val) (by rw [d_sub,de,sub_self])
    refine ⟨Ψ,(modFinite_sub_iff _ _).1 ?_⟩
    rw [hΨ,sub_sub_cancel]; exact f.2
  · rintro ⟨Ψ,hΨ⟩
    refine ⟨⟨Φ.1 - d Ψ,(modFinite_sub_iff _ _).2 hΨ⟩,Subtype.ext (Subtype.ext ?_)⟩
    change d (Φ.1 - d Ψ) = d Φ.1
    rw [d_sub,d_d,sub_zero]

/-- The group of coherent families modulo the trivial families is the cohomology
of the initial-segment cover with finitely supported sections. -/
def quotientEquiv [NoMaxOrder K] [WellFoundedLT K] (n : ℕ) :
    (coherent K A (n+1) ⧸ (classHom (K := K) (A := A) n).ker) ≃+ cohomology K A (n+1) :=
  QuotientAddGroup.quotientKerEquivOfSurjective _ classHom_surjective

theorem subsingleton_iff [NoMaxOrder K] [WellFoundedLT K] :
    Subsingleton (cohomology K A (n+1)) ↔
      ∀ Φ : Family K A (n+1), ModFinite (d Φ) 0 → ∃ Ψ : Family K A n, ModFinite Φ (d Ψ) := by
  constructor
  · intro H Φ hΦ
    exact (class_eq_zero_iff (⟨Φ,hΦ⟩ : coherent K A (n+1))).1 (H.elim _ _)
  · intro H
    have zero (x : cohomology K A (n+1)) : x = 0 := by
      obtain ⟨Φ,rfl⟩ := classHom_surjective x
      exact (class_eq_zero_iff Φ).2 (H Φ.1 Φ.2)
    exact ⟨fun x y => (zero x).trans (zero y).symm⟩

/-- Theorem 6.6 on the initial-segment cover with finitely supported sections. -/
theorem subsingleton_of_ph [Nonempty K] [NoMaxOrder K] [WellFoundedLT K]
    (h : Partition.PH K (n+1) ℕ) : Subsingleton (cohomology K A (n+1)) :=
  subsingleton_iff.2 (trivial_of_ph h)

end
end Coherence.Cech
