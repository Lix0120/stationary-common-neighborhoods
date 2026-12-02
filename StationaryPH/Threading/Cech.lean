import StationaryPH.Threading.AllCoefficients
import StationaryPH.Coherence.Cech

namespace Threading
open Set Coherence
universe u v
variable {K : Type u} [LinearOrder K] {A : Type v} [AddCommGroup A]
noncomputable section

private def familyTwo (φ : Total K A) : Family K A 2 := fun ξ t =>
  φ ⟨(t 0).1,trivial⟩ ⟨(t 1).1,trivial⟩ (t.strictMono (by decide : (0 : Fin 2) < 1)) ⟨ξ,(t 0).2⟩

private def rowsOne (ψ : Family K A 1) : One (univ : Set K) A := fun a ξ =>
  ψ ξ.1 (OrderEmbedding.ofStrictMono (fun _ : Fin 1 => (⟨a.1,ξ.2⟩ : Ioi ξ.1))
    (fun i j h => (h.ne (Subsingleton.elim i j)).elim))

omit [AddCommGroup A] in
private theorem one_value (ψ : Family K A 1) (ξ : K) (t : Fin 1 ↪o Ioi ξ) :
    ψ ξ t = rowsOne ψ ⟨(t 0).1,trivial⟩ ⟨ξ,(t 0).2⟩ := by
  apply congrArg (ψ ξ)
  ext j; rw [Subsingleton.elim j 0]; rfl

private theorem two_coherent_family (φ : Total K A) (h : TwoCoherent φ) : ModFinite (d (familyTwo φ)) 0 := by
  intro s
  let a : (univ : Set K) := ⟨s 0,trivial⟩
  let b : (univ : Set K) := ⟨s 1,trivial⟩
  let c : (univ : Set K) := ⟨s 2,trivial⟩
  have hab : a.1 < b.1 := s.strictMono (by decide : (0 : Fin 3) < 1)
  have hbc : b.1 < c.1 := s.strictMono (by decide : (1 : Fin 3) < 2)
  let f := φ a c (hab.trans hbc)
  let g := res hab.le (φ b c hbc) + φ a b hab
  have E := (rowClass_eq_iff f g).1 (h a b c hab hbc)
  let idx (x : Below s) : Iio a.1 := ⟨x.1,x.2 0⟩
  have hi : Function.Injective idx := fun _ _ e => Subtype.ext (congrArg (fun z : Iio a.1 => z.1) e)
  apply (E.preimage hi.injOn).subset
  intro x hx he
  apply hx
  have e : φ a c (hab.trans hbc) (idx x) = φ b c hbc ⟨x.1,(x.2 0).trans hab⟩ + φ a b hab (idx x) := he
  change (∑ j : Fin 3, ((-1 : ℤ) ^ j.val) • familyTwo φ x.1 (face (above s x) j)) = 0
  rw [Fin.sum_univ_three]
  change (1 : ℤ) • φ b c hbc _ + (-1 : ℤ) • φ a c (hab.trans hbc) (idx x) + (1 : ℤ) • φ a b hab (idx x) = 0
  rw [e]; simp only [one_zsmul,neg_one_zsmul]; abel

private theorem rows_trivializes (φ : Total K A) (ψ : Family K A 1) (h : ModFinite (familyTwo φ) (d ψ)) :
    Trivializes φ (rowsOne ψ) := by
  intro a b hab
  let t : Fin 2 ↪o K := OrderEmbedding.ofStrictMono ![a.1,b.1] (Fin.strictMono_iff_lt_succ.2 (by
    intro i; rw [Subsingleton.elim i 0]; exact hab))
  let idx (x : Iio a.1) : Below t := ⟨x.1,fun j => (show x.1 < t 0 from x.2).trans_le (t.monotone (Fin.zero_le j))⟩
  have hi : Function.Injective idx := fun _ _ e => Subtype.ext (congrArg (fun z : Below t => z.1) e)
  apply (rowClass_eq_iff (φ a b hab) (res hab.le (rowsOne ψ b) - rowsOne ψ a)).2
  apply ((h t).preimage hi.injOn).subset
  intro x hx he
  apply hx
  have eq : φ a b hab x = d ψ x.1 (above t (idx x)) := he
  rw [eq]
  rw [d,Fin.sum_univ_two,one_value ψ,one_value ψ]
  change (1 : ℤ) • rowsOne ψ b _ + (-1 : ℤ) • rowsOne ψ a x = _
  simp [res,sub_eq_add_neg]

/-- A nontrivial coherent two-family gives a nonzero degree-two Čech class on the initial-segment cover. -/
theorem nontrivial_cech_two [NoMaxOrder K] [WellFoundedLT K] (φ : Total K A) (hφ : TwoCoherent φ)
    (h : ∀ ψ, ¬ Trivializes φ ψ) : Nontrivial (Cech.cohomology K A 2) := by
  apply not_subsingleton_iff_nontrivial.1
  intro ht
  obtain ⟨ψ,hψ⟩ := Cech.subsingleton_iff.1 ht (familyTwo φ) (two_coherent_family φ hφ)
  exact h (rowsOne ψ) (rows_trivializes φ ψ hψ)

/-- The cyclic projections in Theorem 1.3 give nonvanishing for every nonzero coefficient group. -/
theorem nontrivial_cech_all_coefficients [NoMaxOrder K] [WellFoundedLT K] (φ : Total K Coefficients)
    (hφ : TwoCoherent φ)
    (h : ∀ (i : CyclicIndex) (ψ : One (univ : Set K) (CyclicGroup i)), ¬ Trivializes (mapTwo (coefficientProjection i) φ) ψ)
    (B : Type v) [AddCommGroup B] [Nontrivial B] : Nontrivial (Cech.cohomology K B 2) := by
  obtain ⟨χ,hχ,ht⟩ := nontrivial_all_coefficients φ hφ h B
  exact nontrivial_cech_two χ hχ ht

end
end Threading
