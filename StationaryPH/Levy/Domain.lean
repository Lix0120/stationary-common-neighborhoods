import StationaryPH.Levy.GroundPower

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {ν : Cardinal.{u}} {l h : ZFSet.{u}}

/-- The domain of q is contained in the domain of p. -/
def Covers (p q : ZFSet.{u}) := ∀ k x, ZFSet.pair k x ∈ q → ∃ y, ZFSet.pair k y ∈ p

def coversF {α : Type} (p q : α) : Fml α :=
  allSets fun i k => allSets fun j x => (hasEdge (j (i q)) (j k) x).imp
    (exSets fun n y => hasEdge (n (j (i p))) (n (j k)) y)

theorem realize_coversF (m : ZFCMinus M) {α : Type} (ρ : α → M) (p q : α) :
    (coversF p q).Realize ρ ↔ Covers (ρ p).1 (ρ q).1 := by
  simp only [coversF,realize_allSets,Language.Formula.realize_imp,realize_hasEdge m.transitive,
    realize_exSets,extend,Sum.elim_inl,Sum.elim_inr]
  constructor
  · intro H k x hx
    obtain ⟨hk,hx'⟩ := coordinates_mem m.transitive (ρ q).2 hx
    obtain ⟨y,hy⟩ := H ⟨k,hk⟩ ⟨x,hx'⟩ hx
    exact ⟨y,hy⟩
  · intro H k x hx
    obtain ⟨y,hy⟩ := H _ _ hx
    exact ⟨⟨y,(coordinates_mem m.transitive (ρ p).2 hy).2⟩,hy⟩

/-- The restriction of p to keys outside the domain of q. -/
def outside (p q : ZFSet.{u}) := p.sep fun z => ∃ k x, z = ZFSet.pair k x ∧ ∀ y, ZFSet.pair k y ∉ q

theorem pair_mem_outside {p q k x : ZFSet.{u}} :
    ZFSet.pair k x ∈ outside p q ↔ ZFSet.pair k x ∈ p ∧ ∀ y, ZFSet.pair k y ∉ q := by
  rw [outside,ZFSet.mem_sep]
  exact and_congr_right fun _ => ⟨fun ⟨_,_,e,hn⟩ => (ZFSet.pair_inj.1 e).1.symm ▸ hn,fun hn => ⟨_,_,rfl,hn⟩⟩

theorem outside_mem (m : ZFCMinus M) {p q : ZFSet.{u}} (hp : p ∈ M) (hq : q ∈ M) : outside p q ∈ M := by
  let φ : Fml (Unit ⊕ Unit) := exSets fun i k => exSets fun j x =>
    isPair (j (i (.inl ()))) (j k) x ⊓ allSets fun n y => (hasEdge (n (j (i (.inr ())))) (n (j k)) y).not
  apply m.sep_mem m.transitive φ (fun _ : Unit => ⟨q,hq⟩) hp
  intro z hz
  simp only [φ,realize_exSets,Language.Formula.realize_inf,realize_isPair m.transitive,realize_allSets,
    Language.Formula.realize_not,realize_hasEdge m.transitive,extend,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨k,x,he,hn⟩
    exact ⟨k,x,he,fun y hy => hn ⟨y,(coordinates_mem m.transitive hq hy).2⟩ hy⟩
  · rintro ⟨k,x,he,hn⟩
    obtain ⟨hk,hx⟩ := coordinates_mem m.transitive hp (he ▸ hz)
    exact ⟨⟨k,hk⟩,⟨x,hx⟩,he,fun y => hn y⟩

theorem Valid.union_of_disjoint_domains {p q : ZFSet.{u}} (hp : Valid ν l h p) (hq : Valid ν l h q)
    (hi : ℵ₀ ≤ ν) (disj : ∀ k x y, ZFSet.pair k x ∈ p → ZFSet.pair k y ∈ q → False) : Valid ν l h (p ∪ q) := by
  refine ⟨(size_union_le p q).trans_lt (add_lt_of_lt hi hp.small hq.small),?_,?_⟩
  · intro z hz; exact (ZFSet.mem_union.1 hz).elim (hp.entry z) (hq.entry z)
  · intro k x y hx hy
    rcases ZFSet.mem_union.1 hx with hx|hx <;> rcases ZFSet.mem_union.1 hy with hy|hy
    · exact hp.functional k x y hx hy
    · exact (disj _ _ _ hx hy).elim
    · exact (disj _ _ _ hy hx).elim
    · exact hq.functional k x y hx hy

variable (m : ZFCMinus M) (hi : ℵ₀ ≤ ν) (l h)
local notation "C₀" => collapse m ν (aleph0_pos.trans_le hi) l h

/-- Conditions deciding values on the whole domain of q form a dense set in M. -/
theorem covers_dense (q : (C₀).Condition) :
    ∀ p : (C₀).Condition, ∃ t ≤ p, Covers ((C₀).code t) ((C₀).code q) := by
  let C := C₀
  intro p
  obtain ⟨hp,vp⟩ := mem_carrier.1 (C.code_mem p)
  obtain ⟨hq,vq⟩ := mem_carrier.1 (C.code_mem q)
  let extra := outside (C.code q) (C.code p)
  have sm : extra ⊆ C.code q := fun _ hz => (ZFSet.mem_sep.1 hz).1
  have valid := vp.union_of_disjoint_domains (vq.subset sm) hi (fun k x y hx hy => (pair_mem_outside.1 hy).2 _ hx)
  have ht := mem_carrier.2 ⟨union_mem_model m.separationReplacement hp (outside_mem m hq hp),valid⟩
  let t := C.ofMem _ ht
  have he : C.code t = C.code p ∪ extra := C.code_ofMem _ _
  refine ⟨t,fun _ hz => he ▸ ZFSet.mem_union.2 (Or.inl hz),?_⟩
  intro k x hx
  by_cases found : ∃ y, ZFSet.pair k y ∈ C.code p
  · obtain ⟨y,hy⟩ := found; exact ⟨y,he ▸ ZFSet.mem_union.2 (Or.inl hy)⟩
  · exact ⟨x,he ▸ ZFSet.mem_union.2 (Or.inr (pair_mem_outside.2 ⟨hx,not_exists.1 found⟩))⟩

theorem covers_mem (hc : (C₀).carrier ∈ M) (q : (C₀).Condition) :
    subsetCode (C₀).code {p | Covers ((C₀).code p) ((C₀).code q)} ∈ M := by
  let n := (C₀).posetIn m hc
  exact n.subset_mem_of_formula m (coversF (.inl ()) (.inr ())) (fun _ : Unit => ⟨_,n.conditions q⟩) _
    (fun p => realize_coversF m _ _ _)

end
end Levy
