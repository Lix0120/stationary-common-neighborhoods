import StationaryPH.Square.Walks

namespace Square
open Set Cardinal Extraction
universe u
variable {κ : Cardinal.{u}}
local notation "K" => κ.ord.toType
noncomputable section

/-- An unbounded chain of coherent rows has a club thread. -/
theorem thread_of_chain (C : CoherentSequence K) (hu : ℵ₀ ≤ κ) {D : Set K}
    (unbd : ∀ a, ∃ b ∈ D, a < b)
    (coh : ∀ a ∈ D, ∀ b ∈ D, a < b → C.row a = C.row b ∩ Iio a) : ∃ T, IsThread C T := by
  let T := {x | ∃ a ∈ D, x ∈ C.row a}
  have cut (a : K) (ha : a ∈ D) : C.row a = T ∩ Iio a := by
    ext x
    refine ⟨fun hx => ⟨⟨a,ha,hx⟩,C.below hx⟩,?_⟩
    rintro ⟨⟨b,hb,hx⟩,hxa⟩
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact (coh a ha b hb hab).symm ▸ ⟨hx,hxa⟩
    · exact hx
    · exact ((coh b hb a ha hba) ▸ hx : _ ∈ C.row a ∩ Iio b).1
  have local_acc {a b : K} (hab : a < b) (hb : b ∈ D) (h : Acc T a) : Acc (C.row b) a := by
    refine ⟨h.1,fun x hx => ?_⟩
    obtain ⟨t,ht,hxt,hta⟩ := h.2 x hx
    exact ⟨t,(cut b hb).symm ▸ ⟨ht,hta.trans hab⟩,hxt,hta⟩
  refine ⟨T,⟨?_,?_⟩,?_⟩
  · intro a h₀ hlim
    obtain ⟨b,hb,hab⟩ := unbd a
    exact ⟨b,hb,C.closed hab (local_acc hab hb ⟨h₀,hlim⟩)⟩
  · intro x
    letI := Cardinal.noMaxOrder hu
    obtain ⟨a,hxa⟩ := exists_gt x
    obtain ⟨b,hb,hab⟩ := unbd a
    obtain ⟨t,ht,hat⟩ := C.cofinal hab
    exact ⟨t,⟨b,hb,ht⟩,hxa.trans_le hat⟩
  · intro a h
    obtain ⟨b,hb,hab⟩ := unbd a
    rw [C.coherent hab (local_acc hab hb h),cut b hb]
    ext x
    exact ⟨fun hx => ⟨hx.1.1,hx.2⟩,fun hx => ⟨⟨hx.1,lt_trans hx.2 hab⟩,hx.2⟩⟩

/-- For unbounded B, rows at points of B omit arbitrarily long intervals with a common left endpoint. -/
theorem gaps_of_no_thread (C : CoherentSequence K) (hκ : κ.IsRegular) (hu : ℵ₀ < κ)
    (none : ¬ ∃ T, IsThread C T) {B : Set K} (ub : ∀ a, ∃ b ∈ B, a < b) :
    ∃ η : K, ∀ γ : K, ∃ β ∈ B, γ < β ∧ ∀ z ∈ C.row β, z < γ → z ≤ η := by
  classical
  by_contra! fails
  choose g hg using fails
  let D := {d : K | (∃ x, x < d) ∧ d ∈ closurePoints g}
  have pt {d b : K} (hd : d ∈ D) (hb : b ∈ B) (hdb : d < b) : d ∈ C.row b := by
    apply C.closed hdb
    refine ⟨hd.1,fun x hx => ?_⟩
    have hxd := hd.2 x hx
    obtain ⟨z,hz,hzg,hxz⟩ := hg x b hb (hxd.trans hdb)
    exact ⟨z,hz,hxz,hzg.trans hxd⟩
  letI := Cardinal.noMaxOrder hu.le
  have ud (x : K) : ∃ d ∈ D, x < d := by
    obtain ⟨b,hb,hxb⟩ := (isClub_closurePoints hκ hu g).unbounded x
    exact ⟨b,⟨⟨x,hxb⟩,hb⟩,hxb⟩
  choose f hf hlt using ud
  let E := {d : K | Acc D d}
  have ue (x : K) : ∃ d ∈ E, x < d := by
    obtain ⟨b,hb,hxb⟩ := (isClub_closurePoints hκ hu f).unbounded x
    exact ⟨b,⟨⟨x,hxb⟩,fun y hy => ⟨f y,hf y,hlt y,hb y hy⟩⟩,hxb⟩
  apply none (thread_of_chain C hu.le ue ?_)
  have restrict {a b : K} (ha : a ∈ E) (hb : b ∈ B) (hab : a < b) : C.row a = C.row b ∩ Iio a := by
    apply C.coherent hab
    refine ⟨ha.1,fun x hx => ?_⟩
    obtain ⟨t,ht,hxt,hta⟩ := ha.2 x hx
    exact ⟨t,pt ht hb (hta.trans hab),hxt,hta⟩
  intro a ha b hb hab
  obtain ⟨c,hc,hbc⟩ := ub b
  rw [restrict ha hc (hab.trans hbc),restrict hb hc hbc]
  ext x
  exact ⟨fun hx => ⟨⟨hx.1,lt_trans hx.2 hab⟩,hx.2⟩,fun hx => ⟨hx.1.1,hx.2⟩⟩

end
end Square
