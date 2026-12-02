import StationaryPH.Threading.FiniteToOne
import Mathlib.Data.Prod.Lex

namespace Threading

open Set Cardinal Filter
universe u v
variable {K : Type u} [LinearOrder K] {A : Type v} [AddCommGroup A]

/-- A global function trivializes the one-family φ modulo finite sets in each row. -/
def OneTrivializes {D : Set K} (φ : One D A) (g : K → A) : Prop :=
  ∀ a : D, rowClass (φ a) = rowClass (fun x : Iio a.val => g x.val)

namespace FiniteToOne

private def extend (p : (a : K) → FiniteRow a) (a x : K) := if h : x < a then (p a).row ⟨x,h⟩ else 0

private def indicator (p : (a : K) → FiniteRow a) (c : A) (a x : K ×ₗ ℕ) : A :=
  if (ofLex x).1 < (ofLex a).1 ∧ (ofLex x).2 = extend p (ofLex a).1 (ofLex x).1 then c else 0

private def encoded (p : (a : K) → FiniteRow a) (c : A) : One (univ : Set (K ×ₗ ℕ)) A :=
  fun a x => indicator p c a.val x.val

private theorem encoded_coherent (p : (a : K) → FiniteRow a) (c : A)
    (hp : ∀ a b, (disagreements (p a).row (p b).row).Finite) : OneCoherent (encoded p c) := by
  classical
  intro a b hab
  let x := (ofLex a.val).1
  let y := (ofLex b.val).1
  have hxy : x ≤ y := (Prod.Lex.lt_iff'.mp hab).1
  let Z := disagreements (p x).row (p y).row
  let A₀ := (fun z => toLex (z,extend p x z)) '' Z
  let A₁ := (fun z => toLex (z,extend p y z)) '' Z
  let A₂ := (fun n : ℕ => toLex (x,n)) '' Iio (ofLex a.val).2
  have hfin : (A₀ ∪ A₁ ∪ A₂).Finite := (((hp x y).image _).union ((hp x y).image _)).union ((finite_Iio _).image _)
  apply (rowClass_eq_iff _ _).mpr
  apply (hfin.preimage (Subtype.val_injective (p := (· ∈ Iio a.val))).injOn).subset
  intro t ht
  let z := (ofLex t.val).1
  let n := (ofLex t.val).2
  change indicator p c b.val t.val ≠ indicator p c a.val t.val at ht
  rcases Prod.Lex.lt_iff.mp t.prop with hz | ⟨hz,hj⟩
  · have hzx : z < x := hz
    have hzy : z < y := hzx.trans_le hxy
    have he : extend p x z ≠ extend p y z := by
      intro h
      apply ht
      change (if z < y ∧ n = extend p y z then c else 0) = (if z < x ∧ n = extend p x z then c else 0)
      simp [h,hzx,hzy]
    have hzZ : z ∈ Z := ⟨hzx,hzy,by simpa only [extend,dif_pos hzx,dif_pos hzy] using he⟩
    left
    by_cases hn : n = extend p x z
    · exact Or.inl ⟨z,hzZ,congrArg (fun m => toLex (z,m)) hn.symm⟩
    · right
      have hn' : n = extend p y z := by
        by_contra hn'
        apply ht
        change (if z < y ∧ n = extend p y z then c else 0) = (if z < x ∧ n = extend p x z then c else 0)
        simp [hn,hn']
      exact ⟨z,hzZ,congrArg (fun m => toLex (z,m)) hn'.symm⟩
  · right
    exact ⟨n,hj,congrArg (fun z => toLex (z,n)) hz.symm⟩

private theorem encoded_nontrivial [Uncountable K] (bound : ∀ f : ℕ → K, ∃ a, ∀ n, f n < a)
    (p : (a : K) → FiniteRow a) {c : A} (hc : c ≠ 0) (g : (K ×ₗ ℕ) → A) : ¬OneTrivializes (encoded p c) g := by
  classical
  intro hg
  let f (x : K) := if h : ∃ n, g (toLex (x,n)) ≠ 0 then Nat.find h else 0
  apply no_global bound p f
  intro a
  let b : K ×ₗ ℕ := toLex (a,0)
  have he := (rowClass_eq_iff _ _).mp (hg ⟨b,trivial⟩)
  let π (t : Iio b) : Iio a := ⟨(ofLex t.val).1, by
    rcases Prod.Lex.lt_iff.mp t.prop with hl | ⟨_,hl⟩
    · exact hl
    · exact (Nat.not_lt_zero _ hl).elim⟩
  apply (he.image π).subset
  intro x hx
  by_contra hout
  have hxg (n : ℕ) : g (toLex (x.val,n)) = if n = (p a).row x then c else 0 := by
    let t : Iio b := ⟨toLex (x.val,n),Prod.Lex.toLex_lt_toLex.mpr (Or.inl x.prop)⟩
    have ht : encoded p c ⟨b,trivial⟩ t = g t.val := by
      by_contra h
      exact hout ⟨t,h,rfl⟩
    simpa [encoded,indicator,b,t,extend, show x.val < a from x.prop] using ht.symm
  have hn : ∃ n, g (toLex (x.val,n)) ≠ 0 := ⟨(p a).row x, by rwa [hxg,if_pos rfl]⟩
  have hm := Nat.find_spec hn
  rw [hxg] at hm
  apply hx
  change (p a).row x = (if h : ∃ n, g (toLex (x.val,n)) ≠ 0 then Nat.find h else 0)
  rw [dif_pos hn]
  by_contra h
  exact hm (if_neg (Ne.symm h))

/-- Over countable initial segments, the finite-to-one system gives a nontrivial one-coherent
family with values in any nontrivial group, using countably many coordinates per vertex. -/
theorem exists_nontrivial_on_lex [WellFoundedLT K] [Uncountable K] [Nontrivial A]
    (hc : ∀ a : K, Countable (Iio a)) (bound : ∀ f : ℕ → K, ∃ a, ∀ n, f n < a) :
    ∃ φ : One (univ : Set (K ×ₗ ℕ)) A, OneCoherent φ ∧ ∀ g, ¬OneTrivializes φ g := by
  obtain ⟨p,hp⟩ := exists_coherent hc
  obtain ⟨c,hc⟩ := exists_ne (0 : A)
  exact ⟨encoded p c,encoded_coherent p c hp,encoded_nontrivial bound p hc⟩

end FiniteToOne
end Threading
