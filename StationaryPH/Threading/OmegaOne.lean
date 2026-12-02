import StationaryPH.Threading.Cofinal
import StationaryPH.Stationary

namespace Threading

open Set Cardinal Ordinal Extraction
open scoped Cardinal Ordinal
universe u v
variable {A : Type v} [AddCommGroup A] [Nontrivial A]

/-- On ω₁, every nonzero coefficient group admits a nontrivial one-coherent family. -/
theorem exists_nontrivial_omegaOne :
    ∃ φ : One (univ : Set (ℵ₁ : Cardinal.{u}).ord.toType) A, OneCoherent φ ∧ ∀ g, ¬OneTrivializes φ g := by
  classical
  let K := (ℵ₁ : Cardinal.{u}).ord.toType
  let W := K ×ₗ ℕ
  have hω : (ℵ₀ : Cardinal.{u}) < ℵ₁ := aleph0_lt_aleph_one
  have hK : #K = ℵ₁ := mk_ord_toType _
  letI : Uncountable K := aleph0_lt_mk_iff.mp (hω.trans_eq hK.symm)
  have hc (a : K) : Countable (Iio a) := (countable_iff_lt_aleph_one _).mpr (mk_Iio_ord_toType a)
  have bound (f : ℕ → K) : ∃ a, ∀ n, f n < a := by
    let t (n : ULift.{u} ℕ) := f n.down
    obtain ⟨a,ha⟩ := exists_strict_bound isRegular_aleph_one
      (mk_range_le (f := t) |>.trans_lt (by simpa using hω))
    exact ⟨a,fun n => ha _ ⟨⟨n⟩,rfl⟩⟩
  obtain ⟨φ,hφ,hn⟩ := FiniteToOne.exists_nontrivial_on_lex (A := A) hc bound
  have small (a : W) : #(Iio a) < ℵ₁ := by
    haveI : Countable (Iic (ofLex a).1) := (countable_iff_lt_aleph_one _).mpr (mk_Iic_lt hω _)
    let f (x : Iio a) : Iic (ofLex a).1 × ℕ := (⟨(ofLex x.val).1,(Prod.Lex.lt_iff'.mp x.prop).1⟩,(ofLex x.val).2)
    have hf : Function.Injective f := fun x y h => Subtype.ext (Prod.ext (congrArg (fun t : Iic (ofLex a).1 × ℕ => t.1.val) h) (congrArg (fun t : Iic (ofLex a).1 × ℕ => t.2) h))
    exact (countable_iff_lt_aleph_one _).mp hf.countable
  have hW : #W = ℵ₁ := by
    change #(K × ℕ) = _
    simp [mk_prod,hK, mul_eq_max hω.le (le_rfl : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀),max_eq_left hω.le]
  have ordW : typeLT W = typeLT K := by
    rw [type_toType]
    refine le_antisymm (le_of_not_gt ?_) (by simpa only [hW] using ord_le_type ((· < ·) : W → W → Prop))
    intro hl
    obtain ⟨x,hx⟩ := typein_surj ((· < ·) : W → W → Prop) hl
    have he := congrArg Ordinal.card hx
    rw [card_ord] at he
    exact (small x).ne he
  let e := OrderIso.ofRelIsoLT (Classical.choice (Ordinal.type_eq.mp ordW))
  exact nontrivial_of_cofinal e.toOrderEmbedding (fun _ => trivial) (fun b => ⟨e.symm b.val, (e.apply_symm_apply b.val).ge⟩) φ hφ hn

end Threading
