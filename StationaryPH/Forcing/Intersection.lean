import StationaryPH.Forcing.Atomic

namespace Forcing.Name

universe u
variable {P : Type u} [Preorder P]

theorem forcesMem_of_tag {ι : Type u} (x : ι → Name P) (s : ι → P)
    (i : ι) {p : P} (h : p ≤ s i) : ForcesMem (x i) (.mk ι x s) p :=
  fun q hq => ⟨q,le_rfl,i,hq.trans h,forcesEq_refl _ _⟩

theorem forcesEq_of_mem_iff {x y : Name P} {p : P}
    (h : ∀ z q, q ≤ p → (ForcesMem z x q ↔ ForcesMem z y q)) : ForcesEq x y p := by
  cases x with | mk _ x s =>
    cases y with | mk _ y t =>
      constructor
      · intro i q hq hs
        exact (h _ _ hq).1 (forcesMem_of_tag x s i hs) q le_rfl
      · intro j q hq ht
        obtain ⟨r,hr,i,hs,he⟩ := (h _ _ hq).2 (forcesMem_of_tag y t j ht) q le_rfl
        exact ⟨r,hr,i,hs,forcesEq_symm he⟩

/-- The name for the intersection of two names. -/
def inter : Name P → Name P → Name P
  | .mk ι x s, y => .mk {a : ι × P // a.2 ≤ s a.1 ∧ ForcesMem (x a.1) y a.2}
      (fun a => x a.val.1) (fun a => a.val.2)

theorem forcesMem_inter (z x y : Name P) (p : P) :
    ForcesMem z (inter x y) p ↔ ForcesMem z x p ∧ ForcesMem z y p := by
  cases x with | mk ι x s =>
    constructor
    · intro h
      constructor
      · intro q hq
        obtain ⟨r,hr,⟨⟨i,t⟩,hi⟩,ht,he⟩ := h q hq
        exact ⟨r,hr,i,ht.trans hi.1,he⟩
      · apply forcesMem_of_dense
        intro q hq
        obtain ⟨r,hr,⟨⟨i,t⟩,hi⟩,ht,he⟩ := h q hq
        exact ⟨r,hr,forcesMem_congr (forcesEq_symm he) (forcesEq_refl _ _) (forcesMem_mono ht hi.2)⟩
    · rintro ⟨hx,hy⟩ q hq
      obtain ⟨r,hr,i,hs,he⟩ := hx q hq
      have hh := forcesMem_congr he (forcesEq_refl _ _) (forcesMem_mono (hr.trans hq) hy)
      exact ⟨r,hr,⟨(i,r),hs,hh⟩,le_rfl,he⟩

end Forcing.Name
