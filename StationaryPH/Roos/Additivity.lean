import StationaryPH.Roos.Support
import StationaryPH.Roos.Coordinate
import StationaryPH.Partition.CountableProduct

namespace Roos
open CategoryTheory Opposite Cardinal Partition
open scoped DirectSum BigOperators
universe u v w
variable {P : ℕ → Type u} [∀ j, Preorder (P j)] (G : ∀ j, System.{u,v} (P j))
noncomputable section

private def evaluate (e : Edge ((j : ℕ) → P j)) (j : ℕ) :
    cocycles (sumSystem P G) →+ Obj (G j) (e.src j) where
  toFun f := f.1 e j
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem evaluate_sum (g : ∀ i, cocycles (G i)) (t : Finset ℕ)
    (e : Edge ((j : ℕ) → P j)) (j : ℕ) :
    evaluate G e j (∑ i ∈ t, includeCocycle G i (g i)) =
      if j ∈ t then (g j).1 ⟨e.src j,e.tgt j,e.le j⟩ else 0 := by
  rw [map_sum]
  by_cases hj : j ∈ t
  · rw [if_pos hj,Finset.sum_eq_single_of_mem j hj]
    · exact DirectSum.of_eq_same _ _
    · intro i _ hij; exact DirectSum.of_eq_of_ne _ _ _ hij
  · rw [if_neg hj]
    exact Finset.sum_eq_zero fun i hi => DirectSum.of_eq_of_ne _ _ _ (fun h => hj (h ▸ hi))

variable [∀ j, Nonempty (P j)] [∀ j, IsDirected (P j) (· ≤ ·)]

/-- A cocycle with support in a fixed finite set gives a class in the image of (8.2). -/
private theorem finite_support_mem_range (f : cocycles (sumSystem P G)) (t : Finset ℕ)
    (ht : ∀ e : Edge ((j : ℕ) → P j), ∀ j ∉ t, f.1 e j = 0) :
    QuotientAddGroup.mk' _ f ∈ (sumH1 G).range := by
  classical
  let base (i : ℕ) := Classical.arbitrary (P i)
  let g (i : ℕ) := restrictCocycle G base i f
  let a (x : (i : ℕ) → P i) : Obj (sumSystem P G) x := DFinsupp.mk t (fun i => potential G base i.val f x)
  let z := ∑ i ∈ t, includeCocycle G i (g i)
  have eq : z + coboundary (sumSystem P G) a = f := by
    apply Subtype.ext
    funext e
    ext j
    have hz := evaluate_sum G g t e j
    change z.val e j = _ at hz
    change z.val e j + (a e.src j - res (G j) (e.le j) (a e.tgt j)) = f.1 e j
    rw [hz]
    by_cases hj : j ∈ t
    · simp only [if_pos hj,a,DFinsupp.mk_apply,dif_pos hj]
      have hd := coordinate_difference G base j f e.src e.tgt e.le
      change f.1 e j - (g j).1 ⟨_,_,_⟩ = _ at hd
      rw [← hd]; abel
    · simp only [if_neg hj,a,DFinsupp.mk_apply,dif_neg hj,map_zero,sub_zero,add_zero,ht e j hj]
  refine ⟨∑ i ∈ t, DirectSum.of _ i (QuotientAddGroup.mk' _ (g i)),?_⟩
  rw [map_sum]
  simp only [sumH1,DirectSum.toAddMonoid_of,includeH1,QuotientAddGroup.map_mk']
  have q : QuotientAddGroup.mk' (coboundary (sumSystem P G)).range z = QuotientAddGroup.mk' _ f :=
    (QuotientAddGroup.mk'_eq_mk' _).2 ⟨coboundary (sumSystem P G) a,⟨a,rfl⟩,eq⟩
  simpa only [z,map_sum] using q

/-- Equation (8.2) for the degree-one Roos groups. -/
def sumH1Equiv (ph : PH ((j : ℕ) → P j) 1 ℕ) :
    (⨁ j, H1 (G j)) ≃+ H1 (sumSystem P G) := by
  refine AddEquiv.ofBijective (sumH1 G) ⟨sumH1_injective G (fun i => Classical.arbitrary (P i)),?_⟩
  intro y
  obtain ⟨f,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary _).range y
  obtain ⟨k,a,ha⟩ := bounded_support_of_ph G ph f
  have mem := finite_support_mem_range G (f - coboundary _ a) (Finset.range (k+1))
    (fun e j hj => ha e j (by simpa [Finset.mem_range] using hj))
  have eq : QuotientAddGroup.mk' (coboundary (sumSystem P G)).range (f - coboundary _ a) = QuotientAddGroup.mk' _ f :=
    (QuotientAddGroup.mk'_eq_mk' _).2 ⟨_,⟨a,rfl⟩,sub_add_cancel _ _⟩
  rwa [eq] at mem

/-- The Roos cohomology isomorphism of Corollary 8.6 under the partition
hypothesis on the product of the two regular uncountable cardinals. -/
def corollary_8_6_roos {κ μ : Cardinal.{w}} (hκ : κ.IsRegular) (hμ : μ.IsRegular)
    (hu : ℵ₀ < κ) (hv : ℵ₀ < μ) (ht : ∀ j, TukeyLE (P j) (κ.ord.toType × μ.ord.toType))
    (ph : PH (κ.ord.toType × μ.ord.toType) 1 ℕ) :
    (⨁ j, H1 (G j)) ≃+ H1 (sumSystem P G) :=
  sumH1Equiv G (ph_countable_product hκ hμ hu hv ht ph)

end
end Roos
