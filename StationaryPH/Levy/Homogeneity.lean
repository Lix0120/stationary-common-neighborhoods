import StationaryPH.Levy.SwapGraph

namespace Levy
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {ν : Cardinal.{u}} {l h : ZFSet.{u}}

/-- Every condition is in a generic filter giving the same collapse extension. -/
theorem generic_through_condition (m : ZFCMinus M) (hi : ℵ₀ ≤ ν)
    (hc : (collapse m ν (aleph0_pos.trans_le hi) l h).carrier ∈ M) :
    let C := collapse m ν (aleph0_pos.trans_le hi) l h
    ∀ G : Set C.Condition, GenericOver M C.code G → ∀ q : C.Condition,
      ∃ H : Set C.Condition, GenericOver M C.code H ∧ extension M C.code H = extension M C.code G ∧ q ∈ H := by
  classical
  intro C G gen q
  have n := C.posetIn m hc
  let D := {p : C.Condition | Covers (C.code p) (C.code q)}
  obtain ⟨r,hr,cr⟩ := gen.meets D (covers_mem l h m hi hc q) (covers_dense l h m hi q)
  let s := C.code r \ outside (C.code r) (C.code q)
  have sub : s ⊆ C.code r := fun _ hz => (ZFSet.mem_diff.1 hz).1
  have hsr := mem_carrier.1 (C.code_mem r)
  have ms : s ∈ M := m.diff_mem hsr.1 (outside_mem m hsr.1 (n.conditions q))
  let a := C.ofMem s (mem_carrier.2 ⟨ms,hsr.2.subset sub⟩)
  have ha : C.code a = s := C.code_ofMem _ _
  have ag : a ∈ G := gen.up (show r ≤ a from fun _ hz => sub (ha ▸ hz)) hr
  have ab : Covers (C.code a) (C.code q) := by
    intro k x hx
    obtain ⟨t,ht⟩ := cr k x hx
    exact ⟨t,ha.symm ▸ ZFSet.mem_diff.2 ⟨ht,fun ho => (pair_mem_outside.1 ho).2 _ hx⟩⟩
  have ba : Covers (C.code q) (C.code a) := by
    intro k x hx
    have H := ZFSet.mem_diff.1 (show ZFSet.pair k x ∈ s from ha ▸ hx)
    by_contra! hn
    exact H.2 (pair_mem_outside.2 ⟨H.1,hn⟩)
  by_cases same : C.code a = C.code q
  · exact ⟨G,gen,rfl,C.code_injective same ▸ ag⟩
  let e : EqualDomains ν l h (C.code a) (C.code q) :=
    ⟨(mem_carrier.1 (C.code_mem a)).2,(mem_carrier.1 (C.code_mem q)).2,ab,ba,same⟩
  let f := e.iso m hi l h a q
  have hf := e.iso_mem m hi l h a q hc
  have dense (p : C.Condition) : ∃ t ∈ {x : C.Condition | Covers (C.code x) (C.code a)}, t ≤ p := by
    obtain ⟨t,ht,ct⟩ := covers_dense l h m hi a p
    exact ⟨t,ct,ht⟩
  refine ⟨DenseIso.image f G,DenseIso.generic m n n C.code_injective C.code_injective f hf dense dense gen,
    (DenseIso.extension_eq m n n C.code_injective C.code_injective f hf dense dense gen).symm,?_⟩
  let i := (⟨a,Covers.refl _⟩ : {p : C.Condition | Covers (C.code p) (C.code a)})
  refine ⟨i,ag,?_⟩
  change C.code q ⊆ C.code (f i).1
  rw [show C.code (f i).1 = swapDomains (C.code a) (C.code q) (C.code a) from e.iso_code m hi l h a q i]
  rw [swapDomains,if_pos (show C.code a ⊆ C.code a from fun _ hz => hz)]
  exact fun _ hz => ZFSet.mem_union.2 (Or.inr hz)

end
end Levy
