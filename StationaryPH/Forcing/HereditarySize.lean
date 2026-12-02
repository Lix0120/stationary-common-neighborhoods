import StationaryPH.Forcing.Extension
import StationaryPH.Forcing.Intersection

namespace Forcing

open Set Cardinal
universe u
variable {P K : Type u}

/-- The transitive closure of {x} has cardinality at most κ. -/
def HasHereditarySizeLE (κ : Cardinal.{u}) (x : ZFSet.{u}) : Prop :=
  ∃ T : ZFSet.{u}, T.IsTransitive ∧ x ∈ T ∧ #(Shrink.{u} T.toSet) ≤ κ

theorem card_range_le {ι : Type u} (f : ι → ZFSet.{u}) :
    #(Shrink.{u} (ZFSet.range f).toSet) ≤ #ι := by
  let g (i : ι) := equivShrink (ZFSet.range f).toSet ⟨f i, ZFSet.mem_range.2 ⟨i,rfl⟩⟩
  apply mk_le_of_surjective (f := g)
  intro a
  obtain ⟨z,rfl⟩ := (equivShrink (ZFSet.range f).toSet).surjective a
  obtain ⟨i,hi⟩ := ZFSet.mem_range.1 z.prop
  exact ⟨i,congrArg _ (Subtype.ext hi)⟩

theorem mem_code_check [Top P] (w : P → ZFSet.{u}) (a z : ZFSet.{u}) :
    z ∈ (check a).code w ↔ ∃ b ∈ a, ZFSet.pair ((check b).code w) (w ⊤) = z := by
  rw [check_eq a, Name.code, ZFSet.mem_range]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,((equivShrink a.toSet).symm i).prop,hi⟩
  · rintro ⟨b,hb,rfl⟩
    exact ⟨equivShrink a.toSet ⟨b,hb⟩,by simp⟩

private theorem sum_bound {κ a b : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (ha : a ≤ κ) (hb : b ≤ κ) : a + b ≤ κ :=
  (add_le_add ha hb).trans_eq (add_eq_self hκ)

/-- Hereditary size of a name made of pairs (check s,p), for s ∈ S and p ∈ P. -/
theorem SubsetName.hereditarySize [Top P] {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (w : P → ZFSet.{u}) {S : ZFSet.{u}} (v : K → ZFSet.{u}) (hv : ∀ k, v k ∈ S)
    (hS : HasHereditarySizeLE κ S) (hP : HasHereditarySizeLE κ (ZFSet.range w))
    (a : SubsetName P K) : HasHereditarySizeLE κ ((a.toName v).code w) := by
  obtain ⟨T,hT,hST,hcardT⟩ := hS
  obtain ⟨U,hU,hPU,hcardU⟩ := hP
  let I := Shrink.{u} T.toSet
  let J := Shrink.{u} U.toSet
  let s (i : I) := ((equivShrink T.toSet).symm i).val
  let p (j : J) := ((equivShrink U.toSet).symm j).val
  have hs {z} (hz : z ∈ T) : ∃ i, s i = z :=
    ⟨equivShrink T.toSet ⟨z,hz⟩,by simp [s]⟩
  have hp {z} (hz : z ∈ U) : ∃ j, p j = z :=
    ⟨equivShrink U.toSet ⟨z,hz⟩,by simp [p]⟩
  have hcond (q : P) : ∃ j, p j = w q := hp (hU _ hPU (ZFSet.mem_range.2 ⟨q,rfl⟩))
  let c (i : I) := (check (s i)).code w
  let L := PUnit.{u+1} ⊕ J ⊕ I ⊕ I ⊕ (I × J) ⊕ (I × J)
  let f : L → ZFSet.{u} := Sum.elim (fun _ => (a.toName v).code w) (Sum.elim p
    (Sum.elim c (Sum.elim (fun i => {c i})
      (Sum.elim (fun ij => {c ij.1,p ij.2}) (fun ij => ZFSet.pair (c ij.1) (p ij.2))))))
  have hpair (i j) : ZFSet.pair (c i) (p j) ∈ ZFSet.range f :=
    ZFSet.mem_range.2 ⟨.inr (.inr (.inr (.inr (.inr (i,j))))),rfl⟩
  have hc (i) : c i ∈ ZFSet.range f := ZFSet.mem_range.2 ⟨.inr (.inr (.inl i)),rfl⟩
  have hw (j) : p j ∈ ZFSet.range f := ZFSet.mem_range.2 ⟨.inr (.inl j),rfl⟩
  refine ⟨ZFSet.range f,?_,ZFSet.mem_range.2 ⟨.inl PUnit.unit,rfl⟩,(card_range_le f).trans ?_⟩
  · intro x hx z hz
    obtain ⟨l,rfl⟩ := ZFSet.mem_range.1 hx
    rcases l with _ | j | i | i | ⟨i,j⟩ | ⟨i,j⟩
    · obtain ⟨⟨⟨k,q⟩,_⟩,rfl⟩ := ZFSet.mem_range.1 hz
      obtain ⟨i,hi⟩ := hs (hT _ hST (hv k))
      obtain ⟨j,hj⟩ := hcond q
      simpa only [c,hi,hj] using hpair i j
    · obtain ⟨j',rfl⟩ := hp (hU _ ((equivShrink U.toSet).symm j).prop hz)
      exact hw j'
    · obtain ⟨b,hb,rfl⟩ := (mem_code_check w (s i) z).1 hz
      obtain ⟨i',hi⟩ := hs (hT _ ((equivShrink T.toSet).symm i).prop hb)
      obtain ⟨j,hj⟩ := hcond ⊤
      simpa only [c,hi,hj] using hpair i' j
    · exact (ZFSet.mem_singleton.1 hz).symm ▸ hc i
    · rcases ZFSet.mem_pair.1 hz with rfl | rfl
      · exact hc i
      · exact hw j
    · rcases ZFSet.mem_pair.1 hz with rfl | rfl
      · exact ZFSet.mem_range.2 ⟨.inr (.inr (.inr (.inl i))),rfl⟩
      · exact ZFSet.mem_range.2 ⟨.inr (.inr (.inr (.inr (.inl (i,j))))),rfl⟩
  · have hprod : #I * #J ≤ κ := (mul_le_mul' hcardT hcardU).trans_eq (mul_eq_self hκ)
    simp only [L,mk_sum,mk_prod,lift_id,mk_eq_one PUnit]
    exact sum_bound hκ (one_le_aleph0.trans hκ) (sum_bound hκ hcardU
      (sum_bound hκ hcardT (sum_bound hκ hcardT (sum_bound hκ hprod hprod))))

theorem HasHereditarySizeLE.card {κ : Cardinal.{u}} {x : ZFSet.{u}}
    (h : HasHereditarySizeLE κ x) : #(Shrink.{u} x.toSet) ≤ κ := by
  obtain ⟨T,hT,hx,hκ⟩ := h
  let inc : x.toSet ↪ T.toSet := ⟨fun y => ⟨y.val,hT _ hx y.prop⟩, fun _ _ he =>
    Subtype.ext (congrArg (fun t : T.toSet => t.val) he)⟩
  let e := (equivShrink x.toSet).symm.toEmbedding.trans (inc.trans (equivShrink T.toSet).toEmbedding)
  exact (mk_le_of_injective e.injective).trans hκ

/-- Lemma 3.1(1). For fixed S the same family of at most 2^κ names suffices for every τ. -/
theorem exists_small_restriction [Preorder P] [OrderTop P] {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (w : P → ZFSet.{u}) (hw : Function.Injective w) (S : ZFSet.{u})
    (hP : HasHereditarySizeLE κ (ZFSet.range w)) (hS : HasHereditarySizeLE κ S) :
    ∃ (J : Type u) (σ : J → Name P), #J ≤ 2 ^ κ ∧
      (∀ j, HasHereditarySizeLE κ ((σ j).code w)) ∧
      ∀ τ : Name P, ∃ j, Name.ForcesEq (σ j) (Name.inter τ (check S)) ⊤ := by
  let e (p : P) : (ZFSet.range w).toSet := ⟨w p,ZFSet.mem_range.2 ⟨p,rfl⟩⟩
  have he : Function.Injective e := fun _ _ h => hw (congrArg Subtype.val h)
  have hcard := (mk_le_of_injective ((equivShrink (ZFSet.range w).toSet).injective.comp he)).trans hP.card
  refine ⟨SubsetName P (Shrink.{u} S.toSet),fun a => a.toName (groundElement S),
    card_subsetNames_le hκ hS.card hcard,?_,?_⟩
  · exact fun a => a.hereditarySize hκ w _ (fun j => ((equivShrink S.toSet).symm j).prop) hS hP
  · intro τ
    refine ⟨niceRestriction τ (groundElement S),Name.forcesEq_of_mem_iff (fun z q _ => ?_)⟩
    exact (forcesMem_restriction τ S z q).trans (Name.forcesMem_inter z τ (check S) q).symm

end Forcing
