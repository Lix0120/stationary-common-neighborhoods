import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Abel
import Mathlib.SetTheory.Ordinal.Topology

namespace Coherence.OrdinalSections
open Set Order Topology
universe u v
noncomputable section

variable {K : Type u} [LinearOrder K] [WellFoundedLT K] [OrderBot K] [SuccOrder K]
    [TopologicalSpace K] [OrderTopology K] {A : Type v} [AddCommGroup A]

omit [WellFoundedLT K] [AddCommGroup A] in
private theorem constant_Ioc (f : K → A) (hf : IsLocallyConstant f) {b : K} (hb : ⊥ < b) :
    ∃ a < b, ∀ x ∈ Ioc a b, f x = f b :=
  (SuccOrder.hasBasis_nhds_Ioc_of_exists_lt ⟨⊥,hb⟩).mem_iff.1 (hf.eventually_eq b)

omit [AddCommGroup A] in
/-- A locally constant function on an ordinal has finitely many jumps below each point. -/
theorem finite_jumps (f : K → A) (hf : IsLocallyConstant f) (b : K) :
    {x | x < b ∧ f (succ x) ≠ f x}.Finite := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    by_cases hb : b = ⊥
    · simp [hb]
    obtain ⟨a,hab,ha⟩ := constant_Ioc f hf (bot_lt_iff_ne_bot.2 hb)
    refine ((ih a hab).insert a).subset ?_
    rintro x ⟨hx,hd⟩
    rcases lt_trichotomy x a with lt | rfl | gt
    · exact Or.inr ⟨lt,hd⟩
    · exact Or.inl rfl
    · exact (hd ((ha (succ x) ⟨gt.trans_le (le_succ _),succ_le_of_lt hx⟩).trans
        (ha x ⟨gt,hx.le⟩).symm)).elim

def extendSection (b : K) (f : LocallyConstant (Iic b) A) : LocallyConstant K A :=
  f.comap ⟨fun x => ⟨min x b,min_le_right _ _⟩,(continuous_id.min continuous_const).subtype_mk _⟩

omit [WellFoundedLT K] [OrderBot K] [SuccOrder K] [AddCommGroup A] in
theorem extendSection_of_le {b : K} (f : LocallyConstant (Iic b) A) (x : K) (hx : x ≤ b) :
    extendSection b f x = f ⟨x,hx⟩ := congrArg f (Subtype.ext (min_eq_left hx))

def jump {b : K} (f : LocallyConstant (Iic b) A) (x : Iio b) : A :=
  f ⟨succ x.1,succ_le_of_lt x.2⟩ - f ⟨x.1,x.2.le⟩

theorem finite_support_jump {b : K} (f : LocallyConstant (Iic b) A) :
    (Function.support (jump f)).Finite := by
  let g := extendSection b f
  refine ((finite_jumps g g.isLocallyConstant b).preimage (f := (Subtype.val : Iio b → K))
    Subtype.val_injective.injOn).subset ?_
  intro x hx
  refine ⟨x.2,?_⟩
  change extendSection b f (succ x.1) ≠ extendSection b f x.1
  rw [extendSection_of_le f _ (succ_le_of_lt x.2),extendSection_of_le f _ x.2.le]
  exact sub_ne_zero.mp hx

/-- The value at zero and the successive differences on a compact initial interval. -/
def jumps (b : K) : LocallyConstant (Iic b) A →+ A × (Iio b →₀ A) where
  toFun f := (f ⟨⊥,bot_le⟩, Finsupp.ofSupportFinite (jump f) (finite_support_jump f))
  map_zero' := by
    apply Prod.ext
    · rfl
    · ext; exact sub_zero _
  map_add' f g := by
    refine Prod.ext ?_ ?_
    · rfl
    ext x
    change jump (f + g) x = jump f x + jump g x
    simp only [jump,LocallyConstant.add_apply]
    abel

theorem constant_of_zero_jumps {b : K} (f : LocallyConstant (Iic b) A)
    (hj : ∀ x : Iio b, jump f x = 0) (x : K) (hx : x ≤ b) : f ⟨x,hx⟩ = f ⟨⊥,bot_le⟩ := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases h : x = ⊥
    · subst x; rfl
    let g := extendSection b f
    obtain ⟨a,hax,ha⟩ := constant_Ioc g g.isLocallyConstant (bot_lt_iff_ne_bot.2 h)
    have hs := ha (succ a) ⟨lt_succ_of_not_isMax hax.not_isMax,succ_le_of_lt hax⟩
    have hab := hax.trans_le hx
    rw [show g (succ a) = _ from extendSection_of_le f _ (succ_le_of_lt hab),
      show g x = _ from extendSection_of_le f _ hx] at hs
    exact hs.symm.trans ((sub_eq_zero.mp (hj ⟨a,hab⟩)).trans (ih a hax hab.le))

theorem jumps_injective (b : K) : Function.Injective (jumps (A := A) b) := by
  apply (injective_iff_map_eq_zero _).2
  intro f hf
  have h₀ := congrArg Prod.fst hf
  have h (i : Iio b) : jump f i = 0 := congrArg (fun p : A × (Iio b →₀ A) => p.2 i) hf
  ext x
  exact (constant_of_zero_jumps f h x.1 x.2).trans h₀

private def step {b : K} (i : Iio b) (c : A) : LocallyConstant (Iic b) A where
  toFun x := if i.1 < x.1 then c else 0
  isLocallyConstant := by
    apply (IsLocallyConstant.iff_exists_open _).2
    intro x
    by_cases h : i.1 < x.1
    · exact ⟨Subtype.val ⁻¹' Ioi i.1,isOpen_Ioi.preimage continuous_subtype_val,h,
        fun y hy => (if_pos hy).trans (if_pos h).symm⟩
    · have hi : IsOpen (Iic i.1) := by rw [← Iio_succ_of_not_isMax i.2.not_isMax]; exact isOpen_Iio
      exact ⟨Subtype.val ⁻¹' Iic i.1,hi.preimage continuous_subtype_val,le_of_not_gt h,
        fun y hy => (if_neg (not_lt_of_ge hy)).trans (if_neg h).symm⟩

private theorem jumps_step {b : K} (i : Iio b) (c : A) :
    jumps b (step i c) = (0,Finsupp.single i c) := by
  classical
  apply Prod.ext
  · exact if_neg (not_lt_of_ge bot_le)
  · ext x
    change (if i.1 < succ x.1 then c else 0) - (if i.1 < x.1 then c else 0) = _
    simp only [lt_succ_iff_of_not_isMax x.2.not_isMax,Finsupp.single_apply]
    rcases lt_trichotomy i x with h | rfl | h
    · simp [h.le,h,ne_of_lt h,show i.1 ≤ x.1 from h.le,show i.1 < x.1 from h]
    · simp
    · simp [not_le_of_gt h,not_lt_of_ge h.le,h.ne',show ¬ i.1 ≤ x.1 from not_le_of_gt h,
        show ¬ i.1 < x.1 from not_lt_of_ge h.le]

theorem jumps_surjective (b : K) : Function.Surjective (jumps (A := A) b) := by
  classical
  rintro ⟨a,F⟩
  have h (g : Iio b →₀ A) : ∃ f, jumps b f = (0,g) := by
    apply Finsupp.induction_linear g
    · exact ⟨0,(jumps b).map_zero⟩
    · intro g g' h h'
      obtain ⟨f,hf⟩ := h
      obtain ⟨f',hf'⟩ := h'
      exact ⟨f+f',by rw [map_add,hf,hf']; exact Prod.ext (zero_add _) rfl⟩
    · exact fun i c => ⟨step i c,jumps_step i c⟩
  have hc : jumps b (LocallyConstant.const _ a) = (a,0) := by
    refine Prod.ext ?_ ?_
    · rfl
    ext i
    exact sub_self _
  obtain ⟨f,hf⟩ := h F
  exact ⟨LocallyConstant.const _ a + f,by rw [map_add,hc,hf]; exact Prod.ext (add_zero _) (zero_add _)⟩

/-- Locally constant sections on [0,b] are given by the value at zero and the finite jump function. -/
def sectionEquiv (b : K) : LocallyConstant (Iic b) A ≃+ A × (Iio b →₀ A) :=
  AddEquiv.ofBijective (jumps b) ⟨jumps_injective b,jumps_surjective b⟩

def restrict {a b : K} (h : a ≤ b) (f : LocallyConstant (Iic b) A) : LocallyConstant (Iic a) A :=
  f.comap ⟨fun x => ⟨x.1,x.2.trans h⟩,continuous_subtype_val.subtype_mk _⟩

@[simp] theorem restrict_value {a b : K} (h : a ≤ b) (f : LocallyConstant (Iic b) A) :
    (sectionEquiv a (restrict h f)).1 = (sectionEquiv b f).1 := rfl

@[simp] theorem restrict_jump {a b : K} (h : a ≤ b) (f : LocallyConstant (Iic b) A) (i : Iio a) :
    (sectionEquiv a (restrict h f)).2 i = (sectionEquiv b f).2 ⟨i.1,i.2.trans_le h⟩ := rfl

end
end Coherence.OrdinalSections
