import StationaryPH.Square.Thread
import StationaryPH.Partition.Extension

namespace Square
open Set Cardinal Extraction Partition
universe u
variable {κ : Cardinal.{u}}
local notation "K" => κ.ord.toType
noncomputable section

/-- Walks from a row in B to any prescribed bounded part of a tail have more than n steps. -/
private theorem long_walks (C : CoherentSequence K) (hκ : κ.IsRegular) (hu : ℵ₀ < κ)
    (none : ¬ ∃ T, IsThread C T) (n : ℕ) (B : Set K) (ub : ∀ a, ∃ b ∈ B, a < b) :
    ∃ t : K, ∀ δ : K, ∃ β ∈ B, δ < β ∧ ∀ α : K, t < α → α ≤ δ → n < C.rho α β := by
  letI := Cardinal.noMaxOrder hu.le
  letI : Nonempty K := Ordinal.toType_nonempty_iff_ne_zero.2 (mt Cardinal.ord_eq_zero.1 (aleph0_pos.trans hu).ne')
  induction n generalizing B with
  | zero =>
    refine ⟨Classical.ofNonempty,fun δ => ?_⟩
    obtain ⟨β,hb,hdb⟩ := ub δ
    refine ⟨β,hb,hdb,fun α _ ha => ?_⟩
    rw [C.rho_of_lt (ha.trans_lt hdb)]; omega
  | succ n ih =>
    obtain ⟨η,hη⟩ := gaps_of_no_thread C hκ hu none ub
    choose b hb hlt gap using hη
    let f (γ : K) := C.step γ (b γ) (hlt γ)
    have uf (x : K) : ∃ a ∈ range f, x < a := by
      obtain ⟨γ,hγ⟩ := exists_gt x
      exact ⟨f γ,mem_range_self γ,hγ.trans_le (C.le_step (hlt γ))⟩
    obtain ⟨t,ht⟩ := ih (range f) uf
    refine ⟨max η t,fun δ => ?_⟩
    obtain ⟨d,hd⟩ := exists_strict_bound hκ (s := f '' Iic δ) (mk_image_le.trans_lt (mk_Iic_lt hu δ))
    obtain ⟨_,⟨γ,rfl⟩,hγ,long⟩ := ht (max δ d)
    have hδγ : δ < γ := lt_of_not_ge fun h => (not_lt_of_ge (le_max_right δ d))
      (hγ.trans (hd (f γ) ⟨γ,h,rfl⟩))
    refine ⟨b γ,hb γ,hδγ.trans (hlt γ),fun α ha hα => ?_⟩
    have h := long α ((le_max_right η t).trans_lt ha) (hα.trans (le_max_left δ d))
    rw [C.rho_of_lt ((hα.trans_lt hδγ).trans (hlt γ)),C.step_eq_of_gap (hlt γ) (hα.trans hδγ.le)
      ((le_max_left η t).trans_lt ha) (gap γ)]
    exact Nat.succ_lt_succ h

/-- The lengths of the minimal walks on every unbounded set are unbounded in ω. -/
theorem unbounded_rho (C : CoherentSequence K) (hκ : κ.IsRegular) (hu : ℵ₀ < κ)
    (none : ¬ ∃ T, IsThread C T) {A : Set K} (ua : ∀ a, ∃ b ∈ A, a < b) (n : ℕ) :
    ∃ α ∈ A, ∃ β ∈ A, α < β ∧ n < C.rho α β := by
  obtain ⟨t,ht⟩ := long_walks C hκ hu none n A ua
  obtain ⟨α,ha,hta⟩ := ua t
  obtain ⟨β,hb,hab,hr⟩ := ht α
  exact ⟨α,ha,β,hb,hab,hr α hta le_rfl⟩

/-- Proposition 8.19 of Bannister–Bergfalk–Moore–Todorcevic in degree one. -/
theorem not_ph_one (hκ : κ.IsRegular) (hu : ℵ₀ < κ) (square : Principle κ) : ¬ PH K 1 ℕ := by
  rintro ph
  obtain ⟨C,none⟩ := square
  letI := Cardinal.noMaxOrder hu.le
  letI : Nonempty K := Ordinal.toType_nonempty_iff_ne_zero.2 (mt Cardinal.ord_eq_zero.1 (aleph0_pos.trans hu).ne')
  let c (v : Fin 2 → K) := C.distance (v 0) (v 1)
  obtain ⟨F,hF,n,hn⟩ := ph c
  let g (x : K) := F (singleton x)
  have ug (a : K) : ∃ x ∈ range g, a < x := by
    obtain ⟨y,hy⟩ := exists_gt a; exact ⟨g y,mem_range_self y,hy.trans_le (hF.1 y)⟩
  obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,hxy,hlarge⟩ := unbounded_rho C hκ hu none ug (n+n)
  let s : Tuple K 2 := ⟨[x,y],by simp,by simp⟩
  have edge (z : K) (hz : z = x ∨ z = y) : g z ≤ F s ∧ C.distance (g z) (F s) = n := by
    have sub : (singleton (n := 1) z).val.Sublist s.val := List.singleton_sublist.2 (by simpa [s] using hz)
    obtain ⟨f,i,j,_,hi,hj⟩ := Flag.exists_of_sublist _ _ sub
    have i₀ : i = 0 := Fin.ext (by have e := f.length_eq i; rw [hi] at e; change 1 = i.val+1 at e; change i.val = 0; omega)
    have j₁ : j = 1 := Fin.ext (by have e := f.length_eq j; rw [hj] at e; change 2 = j.val+1 at e; change j.val = 1; omega)
    subst i; subst j
    have h := hn f
    change C.distance (F (f.face 0)) (F (f.face 1)) = n at h
    rw [hi,hj] at h
    exact ⟨hF.2 _ _ sub,h⟩
  have ⟨_,hx⟩ := edge x (Or.inl rfl)
  have ⟨hy,hy'⟩ := edge y (Or.inr rfl)
  have bound := (C.rho_le_distance hxy.le).trans (C.distance_triangle hxy.le hy)
  rw [hx,hy'] at bound
  exact (not_lt_of_ge bound) hlarge

/-- The partition hypothesis excludes □(κ). -/
theorem not_square_of_ph_one (hκ : κ.IsRegular) (hu : ℵ₀ < κ) (ph : PH K 1 ℕ) : ¬ Principle κ :=
  fun h => not_ph_one hκ hu h ph

end
end Square
