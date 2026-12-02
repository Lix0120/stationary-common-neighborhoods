import StationaryPH.Square.AllProjection
import StationaryPH.Forcing.OrdinalPairing

namespace Square.Jensen.OrdinalPairs
open Set Function Forcing.SetFormula.OrdinalPairing
universe u
noncomputable section

abbrev Pair := Ordinal.{u} × Ordinal.{u}

private def unused (θ : Ordinal.{u}) (s : Iio θ → Pair.{u}) :=
  {p : Pair.{u} | max p.1 p.2 ≤ θ ∧ ∀ i, s i ≠ p}

private def next (θ : Ordinal.{u}) (s : Iio θ → Pair.{u}) : Pair.{u} := open Classical in
  if h : (unused θ s).Nonempty then (IsWellFounded.wf (r := Before)).min (unused θ s) h else (θ,θ)

/-- The increasing enumeration of Gödel's order on ordinal pairs. -/
def point (θ : Ordinal.{u}) : Pair.{u} := next θ (fun i => point i.1)
termination_by θ
decreasing_by exact i.2

theorem bound (θ : Ordinal.{u}) : max (point θ).1 (point θ).2 ≤ θ := by
  classical
  rw [point,next]
  split_ifs with h
  · exact ((IsWellFounded.wf (r := Before)).min_mem _ h).1
  · exact max_le le_rfl le_rfl

private theorem nonempty (θ : Ordinal.{u}) : (unused θ (fun i => point i.1)).Nonempty :=
  ⟨(θ,θ),max_le le_rfl le_rfl,fun i e => by
    have le := (le_max_left (point i.1).1 (point i.1).2).trans (bound i.1)
    change point i.1 = (θ,θ) at e
    rw [e] at le
    exact not_le_of_gt i.2 le⟩

private theorem point_eq_min (θ : Ordinal.{u}) :
    point θ = (IsWellFounded.wf (r := Before)).min (unused θ (fun i => point i.1)) (nonempty θ) := by
  classical
  conv_lhs => rw [point,next,dif_pos (nonempty θ)]

theorem distinct {i j : Ordinal.{u}} (h : i < j) : point i ≠ point j := by
  have m := ((IsWellFounded.wf (r := Before)).min_mem _ (nonempty j)).2 ⟨i,h⟩
  simpa only [← point_eq_min] using m

theorem injective : Injective point.{u} := by
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  exacts [(distinct h e).elim,h,(distinct h e.symm).elim]

private theorem earlier {p : Pair.{u}} {θ : Ordinal.{u}} (h : Before p (point θ)) :
    ∃ i < θ, point i = p := by
  by_contra! no
  have le : max p.1 p.2 ≤ θ := by
    rcases (before_iff _ _).1 h with lt | ⟨eq,_⟩
    exacts [lt.le.trans (bound θ),eq ▸ bound θ]
  let s := (unused θ (fun i => point i.1))
  have hp : p ∈ s := ⟨le,fun i => no _ i.2⟩
  rw [point_eq_min θ] at h
  exact (IsWellFounded.wf (r := Before)).not_lt_min _ (nonempty θ) hp h

theorem before_point {p : Pair.{u}} {θ : Ordinal.{u}} : Before p (point θ) ↔ ∃ i < θ, point i = p := by
  refine ⟨earlier,?_⟩
  rintro ⟨i,hi,rfl⟩
  rcases trichotomous_of Before (point i) (point θ) with h|e|h
  · exact h
  · exact (distinct hi e).elim
  · obtain ⟨j,hj,e⟩ := earlier h
    exact (distinct (hj.trans hi) e).elim

theorem before_points {i j : Ordinal.{u}} : Before (point i) (point j) ↔ i < j := by
  rw [before_point]
  exact ⟨fun ⟨k,h,e⟩ => injective e ▸ h,fun h => ⟨i,h,rfl⟩⟩

/-- The enumeration agrees below each infinite initial ordinal with its
order isomorphism onto the square of that ordinal. -/
theorem point_at_cardinal {κ : Cardinal.{u}} (hk : Cardinal.aleph0 ≤ κ) (i : κ.ord.toType) :
    point (Ordinal.typein (α := κ.ord.toType) (· < ·) i) =
      (Ordinal.typein (α := κ.ord.toType) (· < ·) ((pairing hk).symm i).1,Ordinal.typein (α := κ.ord.toType) (· < ·) ((pairing hk).symm i).2) := by
  let rank (a : κ.ord.toType) := Ordinal.typein (α := κ.ord.toType) (· < ·) a
  let up (p : κ.ord.toType × κ.ord.toType) : Pair.{u} := (rank p.1,rank p.2)
  have ord (p q : κ.ord.toType × κ.ord.toType) : Before (up p) (up q) ↔ Before p q := by
    have sm : StrictMono rank := fun _ _ h => (Ordinal.typein_lt_typein (α := κ.ord.toType) (· < ·)).2 h
    simp only [before_iff,up,← sm.monotone.map_max,sm.lt_iff_lt,sm.injective.eq_iff]
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let ξ := rank i
    let p := (pairing hk).symm i
    change point ξ = up p
    rcases trichotomous_of Before (point ξ) (up p) with h|e|h
    · have ht (j : κ.ord.toType) : rank j < κ.ord := by simpa only [rank,Ordinal.type_toType] using Ordinal.typein_lt_type (α := κ.ord.toType) (· < ·) j
      have ix : ξ < κ.ord := ht i
      have get (η : Ordinal.{u}) (h : η ≤ ξ) : ∃ a : κ.ord.toType, rank a = η :=
        Ordinal.typein_surj (α := κ.ord.toType) (· < ·) (by simpa only [Ordinal.type_toType] using h.trans_lt ix)
      obtain ⟨a,ha⟩ := get _ ((le_max_left _ _).trans (bound ξ))
      obtain ⟨b,hb⟩ := get _ ((le_max_right _ _).trans (bound ξ))
      have eq : up (a,b) = point ξ := Prod.ext ha hb
      have lt := (ord _ _).1 (eq.symm ▸ h)
      let k := pairing hk (a,b)
      have ki : k < i := by simpa only [k,p,RelIso.apply_symm_apply] using (pairing hk).map_rel_iff.2 lt
      have kk := ih k ki
      change point (rank k) = up ((pairing hk).symm k) at kk
      rw [show (pairing hk).symm k = (a,b) from (pairing hk).symm_apply_apply _] at kk
      exact (distinct ((Ordinal.typein_lt_typein (α := κ.ord.toType) (· < ·)).2 ki) (kk.trans eq)).elim
    · exact e
    · obtain ⟨η,hη,e⟩ := earlier h
      obtain ⟨j,hj⟩ := Ordinal.typein_surj (α := κ.ord.toType) (· < ·) (hη.trans (Ordinal.typein_lt_type (α := κ.ord.toType) (· < ·) i))
      have ji : j < i := (Ordinal.typein_lt_typein (α := κ.ord.toType) (· < ·)).1 (hj ▸ hη)
      have hji := ih j ji
      rw [hj] at hji
      have eq : up ((pairing hk).symm j) = up p := hji.symm.trans e
      have ep : (pairing hk).symm j = p := Prod.ext
        (((Ordinal.typein (α := κ.ord.toType) (· < ·)).injective ) (congrArg Prod.fst eq)) (((Ordinal.typein (α := κ.ord.toType) (· < ·)).injective) (congrArg Prod.snd eq))
      exact (ne_of_lt ji ((pairing hk).symm.injective ep)).elim

theorem at_cardinal {κ : Cardinal.{u}} (hk : Cardinal.aleph0 ≤ κ) {p : Pair.{u}}
    (hp : max p.1 p.2 < κ.ord) : ∃ ξ < κ.ord, point ξ = p := by
  have get (x : Ordinal.{u}) (lt : x < κ.ord) : ∃ a : κ.ord.toType, Ordinal.typein (α := κ.ord.toType) (· < ·) a = x :=
    Ordinal.typein_surj (α := κ.ord.toType) (· < ·) (by simpa only [Ordinal.type_toType] using lt)
  obtain ⟨a,ha⟩ := get p.1 ((le_max_left _ _).trans_lt hp)
  obtain ⟨b,hb⟩ := get p.2 ((le_max_right _ _).trans_lt hp)
  let i := pairing hk (a,b)
  have h := point_at_cardinal hk i
  rw [show (pairing hk).symm i = (a,b) from (pairing hk).symm_apply_apply _,ha,hb] at h
  exact ⟨_,by simpa only [Ordinal.type_toType] using Ordinal.typein_lt_type (α := κ.ord.toType) (· < ·) i,h⟩

theorem surjective : Surjective point.{u} := by
  intro p
  let m := max p.1 p.2
  let κ := max Cardinal.aleph0 (Order.succ m.card)
  have lt : m < κ.ord := (Cardinal.lt_ord_succ_card m).trans_le (Cardinal.ord_le_ord.2 (le_max_right _ _))
  obtain ⟨ξ,_,h⟩ := at_cardinal (κ := κ) (le_max_left _ _) lt
  exact ⟨ξ,h⟩

end
end Square.Jensen.OrdinalPairs
