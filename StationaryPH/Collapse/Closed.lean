import StationaryPH.Collapse.Conditions
import StationaryPH.QuotientIdeal
import StationaryPH.Forcing.Boolean

namespace Collapse.Condition
open Set Cardinal Extraction Forcing
universe u
variable {μ : Cardinal.{u}} {K : Type u}

theorem closedBelow (hμ : μ.IsRegular) : ClosedBelow μ (univ : Set (Condition μ K)) := by
  classical
  intro δ _ hd f hf _
  let S := ⋃ i, (f i).dom
  have hS : #S < μ := (card_iUnion_lt_iff_forall_of_isRegular hμ
    ((mk_toType δ).trans_lt (lt_ord.1 hd))).2 (fun i => (f i).small)
  let index (x : S) := (mem_iUnion.1 x.2).choose
  have mem (x : S) : x.1 ∈ (f (index x)).dom := (mem_iUnion.1 x.2).choose_spec
  let q : Condition μ K := ⟨S,hS,fun x => (f (index x)).value ⟨x.1,mem x⟩⟩
  refine ⟨q,trivial,fun i => ⟨subset_iUnion (fun i => (f i).dom) i,?_⟩⟩
  intro x
  let y : S := ⟨x.1,mem_iUnion.2 ⟨i,x.2⟩⟩
  have h₁ := hf (le_max_left (index y) i)
  have h₂ := hf (le_max_right (index y) i)
  exact (h₁.choose_spec ⟨y.1,mem y⟩).symm.trans (h₂.choose_spec x)

private theorem agree {p q s : Condition μ K} (hp : s ≤ p) (hq : s ≤ q)
    {x : μ.ord.toType} (ha : x ∈ p.dom) (hb : x ∈ q.dom) :
    p.value ⟨x,ha⟩ = q.value ⟨x,hb⟩ :=
  (hp.choose_spec ⟨x,ha⟩).symm.trans (hq.choose_spec ⟨x,hb⟩)

theorem separative (hμ : ℵ₀ ≤ μ) [Nontrivial K] : Separative (Condition μ K) := by
  classical
  intro p q hn
  by_cases hs : q.dom ⊆ p.dom
  · exact ⟨p,le_rfl,fun r hp hq => hn ⟨hs,fun x => agree hp hq (hs x.2) x.2⟩⟩
  · obtain ⟨x,hx,hp⟩ := Set.not_subset.1 hs
    obtain ⟨b,hb⟩ := exists_ne (q.value ⟨x,hx⟩)
    let S := insert x p.dom
    have cardS : #S < μ := by
      change #(insert x p.dom : Set μ.ord.toType) < μ
      rw [Set.insert_eq]; exact (mk_union_le _ _).trans_lt (add_lt_of_lt hμ
        (by simpa using one_lt_aleph0.trans_le hμ) p.small)
    let g (s : S) := if h : s.1 ∈ p.dom then p.value ⟨s.1,h⟩ else b
    let r : Condition μ K := ⟨S,cardS,g⟩
    have ext : r ≤ p := ⟨subset_insert _ _,fun j => by simp [r,g,j.2]⟩
    refine ⟨r,ext,fun a ha hq => hb ?_⟩
    simpa only [r,g,dif_neg hp] using (agree ha hq (show x ∈ r.dom from mem_insert _ _) hx)

end Collapse.Condition
