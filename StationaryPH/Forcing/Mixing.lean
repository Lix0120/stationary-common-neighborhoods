import StationaryPH.Forcing.HereditarySize
import Mathlib.Data.Set.Pairwise.Lattice
import Mathlib.Order.Zorn

namespace Forcing

open Set Cardinal
universe u
variable {P : Type u}

theorem HasHereditarySizeLE.mem {κ : Cardinal.{u}} {x y : ZFSet.{u}}
    (h : HasHereditarySizeLE κ x) (hy : y ∈ x) : HasHereditarySizeLE κ y := by
  obtain ⟨T,hT,hx,hκ⟩ := h
  exact ⟨T,hT,hT _ hx hy,hκ⟩

/-- A subset of a range of at most κ sets in H(κ⁺) is in H(κ⁺). -/
theorem hereditarySize_of_subset_range {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {ι : Type u}
    (hi : #ι ≤ κ) {f : ι → ZFSet.{u}} (hf : ∀ i, HasHereditarySizeLE κ (f i))
    {x : ZFSet.{u}} (hx : x ⊆ ZFSet.range f) : HasHereditarySizeLE κ x := by
  choose T hT hmem hcard using hf
  let I (i : ι) := Shrink.{u} (T i).toSet
  let g (i : ι) (a : I i) := ((equivShrink (T i).toSet).symm a).val
  let t := ZFSet.range (Sum.elim (fun _ : PUnit.{u+1} => x) (fun a : Σ i, I i => g a.1 a.2))
  have into (i : ι) {z : ZFSet.{u}} (hz : z ∈ T i) : z ∈ t := by
    exact ZFSet.mem_range.2 ⟨.inr ⟨i,equivShrink (T i).toSet ⟨z,hz⟩⟩,by simp [g]⟩
  refine ⟨t,?_,ZFSet.mem_range.2 ⟨.inl PUnit.unit,rfl⟩,(card_range_le _).trans ?_⟩
  · intro y hy z hz
    obtain ⟨i | ⟨i,a⟩,rfl⟩ := ZFSet.mem_range.1 hy
    · obtain ⟨j,rfl⟩ := ZFSet.mem_range.1 (hx hz)
      exact into j (hmem j)
    · exact into i (hT i _ ((equivShrink (T i).toSet).symm a).prop hz)
  · have hs : #(Σ i, I i) ≤ κ := by
      rw [mk_sigma]
      apply (sum_le_sum _ (fun _ => κ) hcard).trans
      rw [sum_const']
      exact (mul_le_mul' hi le_rfl).trans_eq (mul_eq_self hκ)
    simp only [mk_sum,lift_id,mk_eq_one PUnit]
    exact (add_le_add (one_le_aleph0.trans hκ) hs).trans_eq (add_eq_self hκ)

private theorem small_unorderedPair {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {x y : ZFSet.{u}}
    (hx : HasHereditarySizeLE κ x) (hy : HasHereditarySizeLE κ y) :
    HasHereditarySizeLE κ ({x,y} : ZFSet) := by
  let f (b : ULift.{u} Bool) := if b.down then x else y
  apply hereditarySize_of_subset_range hκ ((lt_aleph0_of_finite _).le.trans hκ) (f := f)
  · rintro ⟨b⟩
    cases b
    · exact hy
    · exact hx
  · intro z hz
    rcases ZFSet.mem_pair.1 hz with rfl | rfl
    · exact ZFSet.mem_range.2 ⟨⟨true⟩,rfl⟩
    · exact ZFSet.mem_range.2 ⟨⟨false⟩,rfl⟩

theorem HasHereditarySizeLE.pair {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {x y : ZFSet.{u}}
    (hx : HasHereditarySizeLE κ x) (hy : HasHereditarySizeLE κ y) :
    HasHereditarySizeLE κ (ZFSet.pair x y) :=
  small_unorderedPair hκ (by simpa using small_unorderedPair hκ hx hx) (small_unorderedPair hκ hx hy)

namespace Name

def index : Name P → Type u
  | .mk ι _ _ => ι

def child (x : Name P) : x.index → Name P := match x with
  | .mk _ y _ => y

def condition (x : Name P) : x.index → P := match x with
  | .mk _ _ s => s

theorem forcesMem_iff {z x : Name P} [Preorder P] {p : P} :
    ForcesMem z x p ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ i : x.index,
      r ≤ x.condition i ∧ ForcesEq z (x.child i) r := by cases x; rfl

theorem pair_mem_code (w : P → ZFSet.{u}) (x : Name P) (i : x.index) :
    ZFSet.pair ((x.child i).code w) (w (x.condition i)) ∈ x.code w := by
  cases x
  exact ZFSet.mem_range.2 ⟨i,rfl⟩

variable [Preorder P]

/-- The mixed name uses every common extension of a condition of A and a tag of its name. -/
def mix (A : Set P) (σ : A → Name P) : Name P :=
  .mk (Σ a : A, {b : (σ a).index × P // b.2 ≤ a.val ∧ b.2 ≤ (σ a).condition b.1})
    (fun i => (σ i.1).child i.2.val.1) (fun i => i.2.val.2)

theorem forcesEq_mix {A : Set P}
    (hA : A.Pairwise (fun p q => ¬ ∃ r, r ≤ p ∧ r ≤ q)) (σ : A → Name P) (a : A) :
    ForcesEq (mix A σ) (σ a) a.val := by
  apply forcesEq_of_mem_iff
  intro z q hq
  constructor
  · intro h
    apply forcesMem_iff.2
    intro t ht
    obtain ⟨r,hr,⟨b,⟨⟨i,s⟩,hs⟩⟩,hrs,he⟩ := h t ht
    have hab : b = a := Subtype.ext (by
      by_contra hn
      exact hA b.prop a.prop hn ⟨r,hrs.trans hs.1,(hr.trans ht).trans hq⟩)
    subst b
    exact ⟨r,hr,i,hrs.trans hs.2,he⟩
  · intro h t ht
    obtain ⟨r,hr,i,hs,he⟩ := forcesMem_iff.1 h t ht
    exact ⟨r,hr,⟨a,⟨(i,r),(hr.trans ht).trans hq,hs⟩⟩,le_rfl,he⟩

theorem mix_hereditarySize {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (w : P → ZFSet.{u})
    (hP : #P ≤ κ) (hw : HasHereditarySizeLE κ (ZFSet.range w)) (A : Set P) (σ : A → Name P)
    (hσ : ∀ a, HasHereditarySizeLE κ ((σ a).code w)) :
    HasHereditarySizeLE κ ((mix A σ).code w) := by
  choose T hT hm hc using hσ
  let I (a : A) := Shrink.{u} (T a).toSet
  let J := (Σ a, I a) × P
  let f (j : J) := ZFSet.pair (((equivShrink (T j.1.1).toSet).symm j.1.2).val) (w j.2)
  have hi : #(Σ a, I a) ≤ κ := by
    rw [mk_sigma]
    apply (sum_le_sum _ (fun _ => κ) hc).trans
    rw [sum_const']
    exact (mul_le_mul' ((mk_set_le A).trans hP) le_rfl).trans_eq (mul_eq_self hκ)
  have hj : #J ≤ κ := by
    simp only [J,mk_prod,lift_id]
    exact (mul_le_mul' hi hP).trans_eq (mul_eq_self hκ)
  apply hereditarySize_of_subset_range hκ hj (f := f)
  · intro j
    exact HasHereditarySizeLE.pair hκ ⟨_,hT _,((equivShrink _).symm j.1.2).prop,hc _⟩
      (hw.mem (ZFSet.mem_range.2 ⟨_,rfl⟩))
  · intro z hz
    obtain ⟨⟨a,⟨⟨i,p⟩,_⟩⟩,rfl⟩ := ZFSet.mem_range.1 hz
    have hpair := hT a _ (hm a) (pair_mem_code w (σ a) i)
    have hsing := hT a _ hpair (ZFSet.mem_pair.2 (Or.inl rfl))
    have hchild := hT a _ hsing (ZFSet.mem_singleton.2 rfl)
    exact ZFSet.mem_range.2 ⟨(⟨a,equivShrink (T a).toSet ⟨_,hchild⟩⟩,p),by simp [f]⟩

theorem forcesEq_of_dense {x y : Name P} {p : P}
    (h : ∀ q ≤ p, ∃ r ≤ q, ForcesEq x y r) : ForcesEq x y p := by
  apply forcesEq_of_mem_iff
  intro z q hq
  constructor <;> intro hz <;> apply forcesMem_of_dense <;> intro t ht
  · obtain ⟨r,hr,he⟩ := h t (ht.trans hq)
    exact ⟨r,hr,forcesMem_congr (forcesEq_refl _ _) he (forcesMem_mono (hr.trans ht) hz)⟩
  · obtain ⟨r,hr,he⟩ := h t (ht.trans hq)
    exact ⟨r,hr,forcesMem_congr (forcesEq_refl _ _) (forcesEq_symm he) (forcesMem_mono (hr.trans ht) hz)⟩

end Name

variable [Preorder P]

/-- A dense subset of a forcing order contains a maximal antichain. -/
theorem exists_predense_antichain (D : Set P) (hd : ∀ p : P, ∃ q ≤ p, q ∈ D) :
    ∃ A ⊆ D, A.Pairwise (fun p q => ¬ ∃ r, r ≤ p ∧ r ≤ q) ∧
      ∀ p : P, ∃ a ∈ A, ∃ r, r ≤ p ∧ r ≤ a := by
  let R (p q : P) := ¬ ∃ r, r ≤ p ∧ r ≤ q
  let S : Set (Set P) := {A | A ⊆ D ∧ A.Pairwise R}
  obtain ⟨A,hA⟩ := zorn_subset S (by
    intro c hc hchain
    refine ⟨⋃₀ c,⟨sUnion_subset (fun t ht => (hc ht).1),?_⟩,fun t ht => subset_sUnion_of_mem ht⟩
    exact (pairwise_sUnion hchain.directedOn).2 (fun t ht => (hc ht).2))
  refine ⟨A,hA.1.1,hA.1.2,?_⟩
  intro p
  obtain ⟨q,hq,hD⟩ := hd p
  by_contra! hn
  have hin (a) (ha : a ∈ A) : R q a := fun ⟨r,hr,hra⟩ => hn a ha r (hr.trans hq) hra
  have hsym : Symmetric R := fun _ _ h ⟨r,h₁,h₂⟩ => h ⟨r,h₂,h₁⟩
  have hs : insert q A ∈ S := ⟨insert_subset hD hA.1.1,
    (pairwise_insert_of_symmetric hsym).2 ⟨hA.1.2,fun a ha _ => hin a ha⟩⟩
  have hqA : q ∈ A := hA.2 hs (subset_insert _ _) (mem_insert _ _)
  exact hin q hqA ⟨q,le_rfl,le_rfl⟩

/-- The mixing step of Lemma 3.1(2). Dense local equality to names in H(κ⁺)
gives one name in H(κ⁺) forced equal to τ by the top condition. -/
theorem exists_small_mix [OrderTop P] {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (w : P → ZFSet.{u}) (hw : Function.Injective w)
    (hP : HasHereditarySizeLE κ (ZFSet.range w)) (τ : Name P)
    (hd : ∀ p : P, ∃ q ≤ p, ∃ σ : Name P, HasHereditarySizeLE κ (σ.code w) ∧ Name.ForcesEq τ σ q) :
    ∃ σ : Name P, HasHereditarySizeLE κ (σ.code w) ∧ Name.ForcesEq τ σ ⊤ := by
  let D := {q : P | ∃ σ : Name P, HasHereditarySizeLE κ (σ.code w) ∧ Name.ForcesEq τ σ q}
  obtain ⟨A,hD,hA,hpred⟩ := exists_predense_antichain D hd
  choose σ hs he using fun a : A => hD a.prop
  let inc (p : P) : (ZFSet.range w).toSet := ⟨w p,ZFSet.mem_range.2 ⟨p,rfl⟩⟩
  have hinj : Function.Injective inc := fun _ _ h => hw (congrArg Subtype.val h)
  have hcard := (mk_le_of_injective ((equivShrink _).injective.comp hinj)).trans hP.card
  refine ⟨Name.mix A σ,Name.mix_hereditarySize hκ w hcard hP A σ hs,Name.forcesEq_of_dense ?_⟩
  intro p _
  obtain ⟨a,ha,r,hr,hra⟩ := hpred p
  let i : A := ⟨a,ha⟩
  exact ⟨r,hr,Name.forcesEq_mono hra (Name.forcesEq_trans (he i) (Name.forcesEq_symm (Name.forcesEq_mix hA σ i)))⟩

end Forcing
