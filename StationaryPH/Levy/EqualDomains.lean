import StationaryPH.Levy.Domain

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {ν : Cardinal.{u}} {l h a b x y : ZFSet.{u}}

theorem Covers.refl (a : ZFSet.{u}) : Covers a a := fun _ x hx => ⟨x,hx⟩
theorem Covers.trans (hab : Covers a b) (hbx : Covers b x) : Covers a x := by
  intro k y hy; obtain ⟨t,ht⟩ := hbx k y hy; exact hab k t ht

theorem subset_of_covers (va : Valid ν l h a) (vy : Functional y)
    (ha : a ⊆ y) (hx : x ⊆ y) (cx : Covers x a) : a ⊆ x := by
  intro z hz; obtain ⟨_,_,_,_,_,_,_,rfl⟩ := va.entry _ hz
  obtain ⟨t,ht⟩ := cx _ _ hz
  change ZFSet.pair _ _ ∈ x
  rw [vy _ _ _ (ha hz) (hx ht)]; exact ht

def replaceDomain (a b x : ZFSet.{u}) := (x \ a) ∪ b

private theorem disjoint_rest (vx : Functional x) (ax : a ⊆ x) (ab : Covers a b)
    {k v t : ZFSet.{u}} (hv : ZFSet.pair k v ∈ x \ a) (ht : ZFSet.pair k t ∈ b) : False := by
  obtain ⟨s,hs⟩ := ab _ _ ht
  have H := ZFSet.mem_diff.1 hv
  exact H.2 ((vx _ _ _ H.1 (ax hs)).symm ▸ hs)

theorem Valid.replaceDomain (vx : Valid ν l h x) (vb : Valid ν l h b)
    (hi : ℵ₀ ≤ ν) (ax : a ⊆ x) (ab : Covers a b) : Valid ν l h (replaceDomain a b x) :=
  (vx.subset (fun _ hz => (ZFSet.mem_diff.1 hz).1)).union_of_disjoint_domains vb hi
    (fun _ _ _ hz hw => disjoint_rest vx.functional ax ab hz hw)

theorem replaceDomain_inverse (vx : Valid ν l h x) (ax : a ⊆ x) (ab : Covers a b) :
    replaceDomain b a (replaceDomain a b x) = x := by
  apply ZFSet.ext; intro z
  by_cases za : z ∈ a
  · exact iff_of_true (ZFSet.mem_union.2 (Or.inr za)) (ax za)
  · simp only [replaceDomain,ZFSet.mem_union,ZFSet.mem_diff,za,not_false_eq_true,and_true,or_false]
    constructor
    · rintro ⟨h,hn⟩; exact h.resolve_right hn
    · intro hz; refine ⟨Or.inl hz,?_⟩
      obtain ⟨_,_,_,_,_,_,_,rfl⟩ := vx.entry _ hz
      exact fun hb => disjoint_rest vx.functional ax ab (ZFSet.mem_diff.2 ⟨hz,za⟩) hb

theorem replaceDomain_mono (xy : x ⊆ y) : replaceDomain a b x ⊆ replaceDomain a b y := by
  intro z hz; rcases ZFSet.mem_union.1 hz with hz|hz
  · exact ZFSet.mem_union.2 (Or.inl (ZFSet.mem_diff.2 ⟨xy (ZFSet.mem_diff.1 hz).1,(ZFSet.mem_diff.1 hz).2⟩))
  · exact ZFSet.mem_union.2 (Or.inr hz)

def swapDomains (a b x : ZFSet.{u}) := by
  classical exact if a ⊆ x then replaceDomain a b x else if b ⊆ x then replaceDomain b a x else x

structure EqualDomains (ν : Cardinal.{u}) (l h a b : ZFSet.{u}) : Prop where
  left : Valid ν l h a
  right : Valid ν l h b
  ab : Covers a b
  ba : Covers b a
  ne : a ≠ b

namespace EqualDomains
variable (e : EqualDomains ν l h a b)
include e

theorem incompatible (vx : Functional x) (ax : a ⊆ x) (bx : b ⊆ x) : False :=
  e.ne (ZFSet.ext fun _ => ⟨fun hz => subset_of_covers e.left vx ax bx e.ba hz,
    fun hz => subset_of_covers e.right vx bx ax e.ab hz⟩)

theorem valid (hi : ℵ₀ ≤ ν) (vx : Valid ν l h x) : Valid ν l h (swapDomains a b x) := by
  classical
  by_cases ax : a ⊆ x
  · simpa only [swapDomains,if_pos ax] using vx.replaceDomain e.right hi ax e.ab
  · by_cases bx : b ⊆ x
    · simpa only [swapDomains,if_neg ax,if_pos bx] using vx.replaceDomain e.left hi bx e.ba
    · simpa only [swapDomains,if_neg ax,if_neg bx] using vx

theorem covers (cx : Covers x a) : Covers (swapDomains a b x) a := by
  classical
  by_cases ax : a ⊆ x
  · intro k y hy
    obtain ⟨v,hv⟩ := e.ba k y hy
    exact ⟨v,by rw [swapDomains,if_pos ax]; exact ZFSet.mem_union.2 (Or.inr hv)⟩
  · by_cases bx : b ⊆ x
    · intro k y hy; exact ⟨y,by rw [swapDomains,if_neg ax,if_pos bx]; exact ZFSet.mem_union.2 (Or.inr hy)⟩
    · simpa only [swapDomains,if_neg ax,if_neg bx] using cx

theorem involution (hi : ℵ₀ ≤ ν) (vx : Valid ν l h x) : swapDomains a b (swapDomains a b x) = x := by
  classical
  let f := swapDomains a b x
  have vf := e.valid hi vx
  change swapDomains a b f = x
  by_cases ax : a ⊆ x
  · have eqf : f = replaceDomain a b x := if_pos ax
    have bf : b ⊆ f := fun _ hz => eqf ▸ ZFSet.mem_union.2 (Or.inr hz)
    rw [swapDomains,if_neg (fun af => e.incompatible vf.functional af bf),if_pos bf,eqf,replaceDomain_inverse vx ax e.ab]
  · by_cases bx : b ⊆ x
    · have eqf : f = replaceDomain b a x := by simp only [f,swapDomains,if_neg ax,if_pos bx]
      have af : a ⊆ f := fun _ hz => eqf ▸ ZFSet.mem_union.2 (Or.inr hz)
      rw [swapDomains,if_pos af,eqf,replaceDomain_inverse vx bx e.ba]
    · have eqf : f = x := by simp only [f,swapDomains,if_neg ax,if_neg bx]
      rw [eqf]; exact eqf

theorem monotone (vy : Functional y) (xy : x ⊆ y) (cx : Covers x a) :
    swapDomains a b x ⊆ swapDomains a b y := by
  classical
  have agree {z : ZFSet.{u}} (vz : Valid ν l h z) (cz : Covers x z) : z ⊆ y ↔ z ⊆ x :=
    ⟨fun zy => subset_of_covers vz vy zy xy cz,fun zx _ hz => xy (zx hz)⟩
  simp only [swapDomains,agree e.left cx,agree e.right (cx.trans e.ab)]
  split
  · exact replaceDomain_mono xy
  · split
    · exact replaceDomain_mono xy
    · exact xy

end EqualDomains
end
end Levy
