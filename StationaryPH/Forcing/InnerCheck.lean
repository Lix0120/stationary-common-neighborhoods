import StationaryPH.Forcing.InnerEvaluation
import StationaryPH.Iteration.NamedPairs

namespace Forcing.Name
open Set FirstOrder SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {Q P : Type u} [Preorder Q] [OrderTop Q]

private theorem mem_singleton_iff {x a : Name Q} {p : Q} :
    x.ForcesMem (a.unorderedPair a) p ↔ x.ForcesEq a p := by
  refine ⟨fun h => forcesEq_of_dense (fun t ht => ?_),fun h => ?_⟩
  · obtain ⟨r,hr,e⟩ := mem_unorderedPair.1 h t ht
    exact ⟨r,hr,e.elim id id⟩
  · exact forcesMem_congr (forcesEq_symm h) (forcesEq_refl _ _) (left_mem_pair a a p)

private theorem pair_first {a b c d : Name Q} {p : Q} (e : (a.orderedPair b).ForcesEq (c.orderedPair d) p) :
    a.ForcesEq c p := by
  have mem := forcesMem_congr (forcesEq_refl _ _) (forcesEq_symm e)
    (left_mem_pair (c.unorderedPair c) (c.unorderedPair d) p)
  apply forcesEq_of_dense
  intro t ht
  obtain ⟨r,hr,h | h⟩ := mem_unorderedPair.1 mem t ht
  · exact ⟨r,hr,mem_singleton_iff.1 (forcesMem_congr (forcesEq_refl _ _) (forcesEq_symm h) (left_mem_pair a a r))⟩
  · exact ⟨r,hr,mem_singleton_iff.1 (forcesMem_congr (forcesEq_refl _ _) (forcesEq_symm h) (left_mem_pair a b r))⟩

private theorem pair_second_or {a b c d : Name Q} {p : Q} (e : (a.orderedPair b).ForcesEq (c.orderedPair d) p) :
    ∀ t ≤ p, ∃ r ≤ t, b.ForcesEq c r ∨ b.ForcesEq d r := by
  have hm := forcesMem_congr (forcesEq_refl _ _) e (right_mem_pair (a.unorderedPair a) (a.unorderedPair b) p)
  intro t ht
  obtain ⟨u,hu,h | h⟩ := mem_unorderedPair.1 hm t ht
  · exact ⟨u,hu,Or.inl (mem_singleton_iff.1 (forcesMem_congr (forcesEq_refl _ _) h (right_mem_pair a b u)))⟩
  · obtain ⟨r,hr,he⟩ := mem_unorderedPair.1 (forcesMem_congr (forcesEq_refl _ _) h (right_mem_pair a b u)) u le_rfl
    exact ⟨r,hr.trans hu,he⟩

theorem orderedPair_inj_forced {a b c d : Name Q} {p : Q} :
    (a.orderedPair b).ForcesEq (c.orderedPair d) p ↔ a.ForcesEq c p ∧ b.ForcesEq d p := by
  refine ⟨fun e => ⟨pair_first e,forcesEq_of_dense (fun t ht => ?_)⟩,fun h => orderedPair_congr h.1 h.2⟩
  obtain ⟨v,hv,h | h⟩ := pair_second_or e t ht
  · obtain ⟨r,hr,k | k⟩ := pair_second_or (forcesEq_symm e) v (hv.trans ht)
    · exact ⟨r,hr.trans hv,forcesEq_trans (forcesEq_mono hr h)
        (forcesEq_symm (forcesEq_trans k (forcesEq_mono (hr.trans (hv.trans ht)) (pair_first e))))⟩
    · exact ⟨r,hr.trans hv,forcesEq_symm k⟩
  · exact ⟨v,hv,h⟩

private theorem check_pair_raw (a b : ZFSet.{u}) (t : Q) :
    (check ({a,b} : ZFSet)).ForcesEq ((check a).unorderedPair (check b)) t := by
  apply forcesEq_of_mem_iff
  intro z p _
  rw [mem_unorderedPair]
  constructor
  · intro h r hr
    obtain ⟨u,hu,x,hx,he⟩ := dense_check_eq h r hr
    rcases ZFSet.mem_pair.1 hx with rfl | rfl
    · exact ⟨_,hu,.inl he⟩
    · exact ⟨_,hu,.inr he⟩
  · intro h; apply forcesMem_of_dense
    intro r hr
    obtain ⟨u,hu,h | h⟩ := h r hr
    · exact ⟨_,hu,forcesMem_congr (forcesEq_symm h) (forcesEq_refl _ _)
        ((forcesMem_check_iff _ _ _).2 (ZFSet.mem_pair.2 (.inl rfl)))⟩
    · exact ⟨_,hu,forcesMem_congr (forcesEq_symm h) (forcesEq_refl _ _)
        ((forcesMem_check_iff _ _ _).2 (ZFSet.mem_pair.2 (.inr rfl)))⟩

theorem check_pair_forced (a b : ZFSet.{u}) (t : Q) :
    (check (ZFSet.pair a b)).ForcesEq ((check a).orderedPair (check b)) t := by
  apply forcesEq_trans (check_pair_raw ({a} : ZFSet) ({a,b} : ZFSet) t)
  apply constantTags_congr
  rintro ⟨v⟩; cases v
  · simpa only [ZFSet.pair_eq_singleton] using check_pair_raw a a t
  · exact check_pair_raw a b t

theorem valuation_checkCode [Top P] (H : Name Q) (w : P → ZFSet.{u}) (a : ZFSet.{u}) {p : Q} (one : (check (w ⊤)).ForcesMem H p) :
    (valuation H (check ((check a).code w))).ForcesEq (check a) p := by
  induction a using ZFSet.inductionOn with | h a ih =>
    apply forcesEq_of_mem_iff
    intro z s hs
    constructor
    · intro hz
      apply forcesMem_of_dense
      intro t ht
      obtain ⟨r,hr,x,y,hp,_,he⟩ := (mem_valuation H _ z s).1 hz t ht
      obtain ⟨u,hu,v,hv,ep⟩ := dense_check_eq hp r le_rfl
      rw [check_eq (P := P),code] at hv
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hv
      let b := groundElement a i
      have hb : b ∈ a := ((equivShrink a.toSet).symm i).2
      have ex := (orderedPair_inj_forced.1 (forcesEq_trans ep (check_pair_forced ((check b).code w) (w ⊤) u))).1
      have hup := hu.trans (hr.trans (ht.trans hs))
      have ez := forcesEq_trans (forcesEq_mono hu he) (forcesEq_trans (valuation_congr H ex) (forcesEq_mono hup (ih b hb)))
      exact ⟨u,hu.trans hr,forcesMem_congr (forcesEq_symm ez) (forcesEq_refl _ _) ((forcesMem_check_iff _ _ u).2 hb)⟩
    · intro hz
      apply (mem_valuation H _ z s).2
      intro t ht
      obtain ⟨u,hu,b,hb,he⟩ := dense_check_eq hz t ht
      have hp : ZFSet.pair ((check b).code w) (w ⊤) ∈ (check a).code w := by
        rw [check_eq (P := P) a,code]
        exact ZFSet.mem_range.2 ⟨equivShrink _ ⟨b,hb⟩,by simp [groundElement]⟩
      have hup := hu.trans (ht.trans hs)
      exact ⟨u,hu,check ((check b).code w),check (w ⊤),forcesMem_congr (check_pair_forced _ _ u) (forcesEq_refl _ _)
        ((forcesMem_check_iff _ _ u).2 hp),forcesMem_mono hup one,
        forcesEq_trans he (forcesEq_symm (forcesEq_mono hup (ih b hb)))⟩

end
end Forcing.Name
