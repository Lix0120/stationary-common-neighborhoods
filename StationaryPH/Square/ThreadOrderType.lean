import StationaryPH.Square.Thread
import StationaryPH.Connectivity

namespace Square
open Set Cardinal Extraction
open scoped Ordinal
universe u
variable {κ : Cardinal.{u}}
local notation "K" => κ.ord.toType
noncomputable section

/-- On a club of κ, the order type of a threaded row at α is α. -/
theorem IsThread.club_orderType {C : CoherentSequence K} {T : Set K} (h : IsThread C T)
    (hr : κ.IsRegular) (hu : ℵ₀ < κ) :
    ∃ D : Set K, IsClub D ∧ ∀ a ∈ D, Acc T a ∧ typeLT (C.row a) = Ordinal.typein (α := K) (· < ·) a := by
  classical
  haveI : Infinite K := infinite_iff.mpr (by simpa using hu.le)
  let b : K := Classical.arbitrary K
  have card : #T = κ := by
    apply le_antisymm ((mk_set_le _).trans_eq (mk_ord_toType _))
    apply le_trans (b := @Order.cof K (· ≤ ·))
    · rw [← Ordinal.cof_eq_cof_toType,hr.cof_eq]
    · exact Order.cof_le _ fun x => by obtain ⟨y,hy,hxy⟩ := h.1.unbounded x; exact ⟨y,hy,hxy.le⟩
  let e := increasingEnumeration card
  let f : K → K := fun a => (e a).1
  have incr : StrictMono f := fun _ _ hlt => e.strictMono hlt
  choose next inT greater using h.1.unbounded
  letI := Cardinal.noMaxOrder hu.le
  let H := closurePoints (fun x => max (f x) (next x))
  have hH : IsClub H := isClub_closurePoints hr hu _
  refine ⟨H ∩ Ioi b,hH.inter (IsClub.Ioi b) hr hu,?_⟩
  intro a ha
  have acc : Acc T a := ⟨⟨b,ha.2⟩,fun x hx =>
    ⟨next x,inT x,greater x,(le_max_right _ _).trans_lt (ha.1 x hx)⟩⟩
  refine ⟨acc,?_⟩
  rw [h.2 a acc]
  let iso : (Iio a) ≃o ↥(T ∩ Iio a) :=
    { toFun := fun x => ⟨f x.1,(e x.1).2,(le_max_left _ _).trans_lt (ha.1 x.1 x.2)⟩
      invFun := fun y =>
        let i := e.symm ⟨y.1,y.2.1⟩
        have hi : f i = y.1 := congrArg Subtype.val (e.apply_symm_apply _)
        ⟨i,incr.le_apply.trans_lt (hi ▸ y.2.2)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => by
        apply Subtype.ext
        exact congrArg (fun t : T => t.val) (e.apply_symm_apply (⟨y.1,y.2.1⟩ : T))
      map_rel_iff' := fun {x y} => incr.le_iff_le }
  exact (Ordinal.type_eq.mpr ⟨iso.toRelIsoLT.symm⟩).trans (Ordinal.type_subrel (α := K) (· < ·) a)

/-- A stationary set of limit rows with order type below the index excludes a thread. -/
theorem no_thread_of_regressive_orderType {C : CoherentSequence K} (hr : κ.IsRegular)
    (hu : ℵ₀ < κ) (hs : Stationary {a : K | typeLT (C.row a) < Ordinal.typein (α := K) (· < ·) a}) :
    ¬ ∃ T, IsThread C T := by
  rintro ⟨T,h⟩
  obtain ⟨D,hD,rows⟩ := h.club_orderType hr hu
  obtain ⟨a,small,ha⟩ := hs D hD
  exact (rows a ha).2.not_lt small

/-- The order bound for a Jensen square at a successor cardinal remains an obstruction
in every outer universe where κ is regular. -/
theorem no_thread_of_bounded_orderType {C : CoherentSequence K} (hr : κ.IsRegular)
    (hu : ℵ₀ < κ) {η : Ordinal.{u}} (hη : η < κ.ord)
    (bound : ∀ a, Acc univ a → typeLT (C.row a) ≤ η) : ¬ ∃ T, IsThread C T := by
  rintro ⟨T,h⟩
  obtain ⟨D,hD,rows⟩ := h.club_orderType hr hu
  have ht : η < typeLT K := by simpa only [Ordinal.type_toType] using hη
  obtain ⟨b,hb⟩ := Ordinal.typein_surj (α := K) (· < ·) ht
  obtain ⟨a,ha,hba⟩ := hD.unbounded b
  obtain ⟨acc,eq⟩ := rows a ha
  have lim : Acc univ a := ⟨acc.1,fun x hx => by
    obtain ⟨t,_,hxt,hta⟩ := acc.2 x hx
    exact ⟨t,trivial,hxt,hta⟩⟩
  exact not_lt_of_ge (bound a lim) (by rw [eq,← hb]; exact (Ordinal.typein_lt_typein _).2 hba)

/-- In the case of a thread, indices in Q form an unbounded chain if all other rows on
a club have order type below their index (Shelah–Stanley, Proposition 6.1). -/
theorem IsThread.chain_of_regressive_off {C : CoherentSequence K} {T : Set K} (h : IsThread C T)
    (hr : κ.IsRegular) (hu : ℵ₀ < κ) {A Q : Set K} (club : IsClub A)
    (small : ∀ a ∈ A, a ∉ Q → typeLT (C.row a) < Ordinal.typein (α := K) (· < ·) a) :
    ∃ X ⊆ Q, IsClub X ∧ ∀ a ∈ X, ∀ b ∈ X, a < b → Acc (C.row b) a := by
  obtain ⟨D,hD,rows⟩ := h.club_orderType hr hu
  refine ⟨A ∩ D,?_,club.inter hD hr hu,?_⟩
  · intro a ha
    by_contra hn
    exact (rows a ha.2).2.not_lt (small a ha.1 hn)
  · intro a ha b hb hab
    obtain ⟨nz,ha'⟩ := (rows a ha.2).1
    rw [h.2 b (rows b hb.2).1]
    refine ⟨nz,?_⟩
    intro x hx
    obtain ⟨t,ht,hxt,hta⟩ := ha' x hx
    exact ⟨t,⟨ht,hta.trans hab⟩,hxt,hta⟩

end
end Square
