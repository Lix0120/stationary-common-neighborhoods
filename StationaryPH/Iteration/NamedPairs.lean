import Mathlib.Data.Finite.Sum
import StationaryPH.Iteration.MasterIteration
import StationaryPH.Forcing.CheckedQuantifiers

namespace Forcing.Name
universe u
variable {S : Type u} [Preorder S] [OrderTop S]

omit [OrderTop S] in
theorem eq_of_subset {a b : Name S} {s : S} (h : a.ForcesSubset b s) (k : b.ForcesSubset a s) : a.ForcesEq b s := by
  cases a with | mk I a c =>
    cases b with | mk J b d =>
      constructor
      · intro i t ht hi
        have H := h (a i) t ht (fun u hu => ⟨u,le_rfl,i,hu.trans hi,forcesEq_refl _ _⟩)
        exact H t le_rfl
      · intro j t ht hj
        have H := k (b j) t ht (fun u hu => ⟨u,le_rfl,j,hu.trans hj,forcesEq_refl _ _⟩)
        obtain ⟨u,hu,i,hi,he⟩ := H t le_rfl
        exact ⟨u,hu,i,hi,forcesEq_symm he⟩

theorem mem_unorderedPair {a b z : Name S} {s : S} : z.ForcesMem (a.unorderedPair b) s ↔
    ∀ t ≤ s, ∃ u ≤ t, z.ForcesEq a u ∨ z.ForcesEq b u := by
  constructor
  · intro H t ht; obtain ⟨u,hu,⟨i⟩,_,he⟩ := H t ht
    cases i
    · exact ⟨u,hu,.inl he⟩
    · exact ⟨u,hu,.inr he⟩
  · intro H t ht; obtain ⟨u,hu,h | h⟩ := H t ht
    · exact ⟨u,hu,⟨false⟩,le_top,h⟩
    · exact ⟨u,hu,⟨true⟩,le_top,h⟩

theorem left_mem_pair (a b : Name S) (s : S) : a.ForcesMem (a.unorderedPair b) s :=
  mem_unorderedPair.2 fun t _ => ⟨t,le_rfl,.inl (forcesEq_refl _ _)⟩

theorem right_mem_pair (a b : Name S) (s : S) : b.ForcesMem (a.unorderedPair b) s :=
  mem_unorderedPair.2 fun t _ => ⟨t,le_rfl,.inr (forcesEq_refl _ _)⟩

theorem upair_congr {a b x y : Name S} {s : S} (ha : a.ForcesEq x s) (hb : b.ForcesEq y s) :
    (a.unorderedPair b).ForcesEq (x.unorderedPair y) s := by
  apply constantTags_congr; rintro ⟨i⟩; cases i <;> assumption

end Forcing.Name

namespace Forcing.ForcedEmbedding
open Set FirstOrder SetFormula Cardinal
universe u
noncomputable section
variable {κ : Cardinal.{u}} {W : Set ZFSet.{u}} {S : Type u} [Preorder S] [OrderTop S] {p : S}
variable (j : ForcedEmbedding W κ S p) {α : Type} {q : S}

theorem local_member {a x : Name S} (hq : q ≤ p) (ha : a.ForcesMem j.target q) (hx : x.ForcesMem a q) :
    ∃ y : j.T, y.1.ForcesEq x q := extend_local_name j.target p q j.seed x (j.transitive _ _ q hq ha hx)

theorem holds_subset (ρ : α → j.T) (hq : q ≤ p) (a b : α) :
    Holds j.T (isSubset a b) ρ q ↔ (ρ a).1.ForcesSubset (ρ b).1 q := by
  rw [isSubset,allIn,holds_allSets]; constructor
  · intro H z u hu hm
    obtain ⟨x,he⟩ := j.local_member (hu.trans hq) (Name.forcesMem_mono (hu.trans hq) (ρ a).2) hm
    have hx := H x u hu (Name.forcesMem_congr (Name.forcesEq_symm he) (Name.forcesEq_refl _ _) hm)
    exact Name.forcesMem_congr he (Name.forcesEq_refl _ _) hx
  · exact fun H z u hu hm => H z.1 u hu hm

theorem holds_upair (ρ : α → j.T) (hq : q ≤ p) (a b c : α) :
    Holds j.T (isUnorderedPair a b c) ρ q ↔ (ρ a).1.ForcesEq ((ρ b).1.unorderedPair (ρ c).1) q := by
  rw [isUnorderedPair,holds_inf,holds_inf,allIn,holds_allSets]
  constructor
  · rintro ⟨⟨hb,hc⟩,H⟩
    apply Name.eq_of_subset
    · intro z u hu hm
      obtain ⟨x,eq⟩ := j.local_member (hu.trans hq) (Name.forcesMem_mono (hu.trans hq) (ρ a).2) hm
      have F := H x u hu (Name.forcesMem_congr (Name.forcesEq_symm eq) (Name.forcesEq_refl _ _) hm)
      apply Name.mem_unorderedPair.2
      intro t ht; obtain ⟨v,hv,h⟩ := (holds_sup_dense ..).1 F t ht
      have e := Name.forcesEq_symm (Name.forcesEq_mono (hv.trans ht) eq)
      exact ⟨v,hv,h.imp (Name.forcesEq_trans e) (Name.forcesEq_trans e)⟩
    · intro z u hu hz; apply Name.forcesMem_of_dense; intro t ht
      obtain ⟨v,hv,h | h⟩ := Name.mem_unorderedPair.1 hz t ht
      · exact ⟨v,hv,Name.forcesMem_congr (Name.forcesEq_symm h) (Name.forcesEq_refl _ _) (Name.forcesMem_mono (hv.trans (ht.trans hu)) hb)⟩
      · exact ⟨v,hv,Name.forcesMem_congr (Name.forcesEq_symm h) (Name.forcesEq_refl _ _) (Name.forcesMem_mono (hv.trans (ht.trans hu)) hc)⟩
  · intro H
    refine ⟨⟨Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_symm H) (Name.left_mem_pair _ _ _),
      Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_symm H) (Name.right_mem_pair _ _ _)⟩,?_⟩
    intro x u hu hx
    apply (holds_sup_dense ..).2
    exact Name.mem_unorderedPair.1 (Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_mono hu H) hx)

theorem holds_singleton [Finite α] (ρ : α → j.T) (hq : q ≤ p) (a b : α) :
    Holds j.T (isSingleton a b) ρ q ↔ (ρ a).1.ForcesEq ((ρ b).1.unorderedPair (ρ b).1) q := by
  rw [← j.holds_upair ρ hq a b b]
  apply j.formula_iff _ _ _ _ hq
  intro z
  rw [realize_isSingleton j.source.transitive,realize_isUnorderedPair j.source.transitive]
  simp

theorem holds_opair [Finite α] (ρ : α → j.T) (hq : q ≤ p) (a b c : α) :
    Holds j.T (isPair a b c) ρ q ↔ (ρ a).1.ForcesEq ((ρ b).1.orderedPair (ρ c).1) q := by
  let A := (ρ a).1
  let L := (ρ b).1.unorderedPair (ρ b).1
  let R := (ρ b).1.unorderedPair (ρ c).1
  change _ ↔ A.ForcesEq (L.unorderedPair R) q
  rw [isPair,holds_exIn]
  constructor
  · intro H; apply Name.forcesEq_of_dense; intro t ht
    obtain ⟨u,hu,x,_,H⟩ := H t ht
    obtain ⟨hx,hd⟩ := (holds_inf ..).1 H
    have ex := (j.holds_singleton _ (hu.trans (ht.trans hq)) _ _).1 hx
    obtain ⟨v,hv,y,_,hy⟩ := (holds_exIn ..).1 hd u le_rfl
    obtain ⟨hy,hA⟩ := (holds_inf ..).1 hy
    have ey := (j.holds_upair _ (hv.trans (hu.trans (ht.trans hq))) _ _ _).1 hy
    have eA := (j.holds_upair _ (hv.trans (hu.trans (ht.trans hq))) _ _ _).1 hA
    exact ⟨v,hv.trans hu,Name.forcesEq_trans eA (Name.upair_congr (Name.forcesEq_mono hv ex) ey)⟩
  · intro h t ht
    let e := Name.forcesEq_mono ht h
    have mem (x : Name S) (hm : x.ForcesMem (L.unorderedPair R) t) : x.ForcesMem A t :=
      Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_symm e) hm
    have ht' := ht.trans hq
    have hA := Name.forcesMem_mono ht' (ρ a).2
    have hL := mem L (Name.left_mem_pair _ _ _)
    have hR := mem R (Name.right_mem_pair _ _ _)
    obtain ⟨x,hx⟩ := j.local_member ht' hA hL
    obtain ⟨y,hy⟩ := j.local_member ht' hA hR
    refine ⟨t,le_rfl,x,Name.forcesMem_congr (Name.forcesEq_symm hx) (Name.forcesEq_refl _ _) hL,(holds_inf ..).2 ⟨?_,?_⟩⟩
    · exact (j.holds_singleton (addArg ρ x) ht' (.inr ()) (.inl b)).2 hx
    · apply (holds_exIn ..).2; intro u hu
      let ρ' := addArg (addArg ρ x) y
      refine ⟨u,le_rfl,y,Name.forcesMem_mono hu (Name.forcesMem_congr (Name.forcesEq_symm hy) (Name.forcesEq_refl _ _) hR),(holds_inf ..).2 ⟨?_,?_⟩⟩
      · exact (j.holds_upair ρ' (hu.trans ht') (.inr ()) (.inl (.inl b)) (.inl (.inl c))).2 (Name.forcesEq_mono hu hy)
      · exact (j.holds_upair ρ' (hu.trans ht') (.inl (.inl a)) (.inl (.inr ())) (.inr ())).2
          (Name.forcesEq_mono hu (Name.forcesEq_trans e (Name.forcesEq_symm (Name.upair_congr hx hy))))

end
end Forcing.ForcedEmbedding
