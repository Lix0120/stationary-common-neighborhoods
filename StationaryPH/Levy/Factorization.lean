import StationaryPH.Levy.Poset

namespace Levy
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section

/-- The cut at m of the interval [l,h) in N. -/
structure Cut (N : Set ZFSet.{u}) (ν : Cardinal.{u}) where
  model : ZFCMinus N
  infinite : ℵ₀ ≤ ν
  l : ZFSet.{u}
  m : ZFSet.{u}
  h : ZFSet.{u}
  lm : l ⊆ m
  mh : m ⊆ h
  trans : h.IsTransitive
  index_mem : ordinalSet ν ∈ N
  middle_mem : m ∈ N
  upper_mem : h ∈ N

namespace Cut
variable {N : Set ZFSet.{u}} {ν : Cardinal.{u}} (C : Cut N ν)

abbrev P := collapse C.model ν (aleph0_pos.trans_le C.infinite) C.l C.m
abbrev Q := collapse C.model ν (aleph0_pos.trans_le C.infinite) C.m C.h
abbrev R := collapse C.model ν (aleph0_pos.trans_le C.infinite) C.l C.h
abbrev U := block ν C.m C.h

theorem block_mem : C.U ∈ N := C.model.prod_mem (C.model.prod_mem C.middle_mem C.index_mem) C.upper_mem

theorem low_subset (p : C.P.Condition) : C.P.code p ⊆ C.U := by
  intro z hz
  obtain ⟨a,ha,_,i,hi,b,hb,rfl⟩ := (mem_carrier.1 (C.P.code_mem p)).2.entry z hz
  exact (tag_mem_block hi (C.trans a (C.mh ha) hb)).2 ha

theorem high_disjoint (q : C.Q.Condition) {z : ZFSet.{u}} (hz : z ∈ C.Q.code q) : z ∉ C.U := by
  obtain ⟨a,ha,hm,i,hi,b,hb,rfl⟩ := (mem_carrier.1 (C.Q.code_mem q)).2.entry z hz
  exact fun ht => hm ((tag_mem_block hi (C.trans a ha hb)).1 ht)

def restrict (r : C.R.Condition) : C.P.Condition × C.Q.Condition := by
  have H := mem_carrier.1 (C.R.code_mem r)
  have hr := H.1
  have hs := H.2.split (m := C.m) C.trans
  exact (C.P.ofMem _ (mem_carrier.2 ⟨inter_mem_model C.model.separationReplacement hr C.block_mem,hs.1⟩),
    C.Q.ofMem _ (mem_carrier.2 ⟨C.model.diff_mem hr C.block_mem,hs.2⟩))

def join (p : C.P.Condition × C.Q.Condition) : C.R.Condition := by
  have hp := mem_carrier.1 (C.P.code_mem p.1)
  have hq := mem_carrier.1 (C.Q.code_mem p.2)
  exact C.R.ofMem _ (mem_carrier.2 ⟨union_mem_model C.model.separationReplacement hp.1 hq.1,hp.2.union C.infinite C.lm C.mh hq.2⟩)

@[simp] theorem restrict_fst (r : C.R.Condition) : C.P.code (C.restrict r).1 = C.R.code r ∩ C.U := by
  simp [restrict]
@[simp] theorem restrict_snd (r : C.R.Condition) : C.Q.code (C.restrict r).2 = C.R.code r \ C.U := by
  simp [restrict]
@[simp] theorem code_join (p : C.P.Condition × C.Q.Condition) : C.R.code (C.join p) = C.P.code p.1 ∪ C.Q.code p.2 := by
  simp [join]

/-- Equation (3.3). The inverse of restriction is union. -/
def iso : C.R.Condition ≃o C.P.Condition × C.Q.Condition where
  toFun := C.restrict
  invFun := C.join
  left_inv r := by
    apply C.R.code_injective
    rw [C.code_join,C.restrict_fst,C.restrict_snd]
    apply ZFSet.ext; intro z; simp only [ZFSet.mem_union,ZFSet.mem_inter,ZFSet.mem_diff]; tauto
  right_inv p := by
    apply Prod.ext
    · apply C.P.code_injective
      rw [C.restrict_fst,C.code_join]
      apply ZFSet.ext; intro z; simp only [ZFSet.mem_inter,ZFSet.mem_union]
      exact ⟨fun ⟨h,hu⟩ => h.elim id (fun hq => (C.high_disjoint _ hq hu).elim),fun h => ⟨Or.inl h,C.low_subset _ h⟩⟩
    · apply C.Q.code_injective
      rw [C.restrict_snd,C.code_join]
      apply ZFSet.ext; intro z; simp only [ZFSet.mem_diff,ZFSet.mem_union]
      exact ⟨fun ⟨h,hu⟩ => h.elim (fun hp => (hu (C.low_subset _ hp)).elim) id,fun h => ⟨Or.inr h,C.high_disjoint _ h⟩⟩
  map_rel_iff' := by
    intro a b
    change (C.P.code (C.restrict b).1 ⊆ C.P.code (C.restrict a).1 ∧
      C.Q.code (C.restrict b).2 ⊆ C.Q.code (C.restrict a).2) ↔ C.R.code b ⊆ C.R.code a
    simp only [restrict_fst,restrict_snd]
    constructor
    · rintro ⟨hl,hr⟩ z hz
      by_cases h : z ∈ C.U
      · exact (ZFSet.mem_inter.1 (hl (ZFSet.mem_inter.2 ⟨hz,h⟩))).1
      · exact (ZFSet.mem_diff.1 (hr (ZFSet.mem_diff.2 ⟨hz,h⟩))).1
    · intro h
      exact ⟨fun _ hz => ZFSet.mem_inter.2 (And.imp_left (fun hx => h hx) (ZFSet.mem_inter.1 hz)),
        fun _ hz => ZFSet.mem_diff.2 (And.imp_left (fun hx => h hx) (ZFSet.mem_diff.1 hz))⟩

theorem iso_graph_mem (hR : C.R.carrier ∈ N) :
    graph C.R.code (prodCode C.P.code C.Q.code ∘ C.iso) ∈ N := by
  have ht : Term N C.R.code (fun r => C.R.code r \ C.U) := .diff .input (.param C.block_mem)
  have hi : Term N C.R.code (fun r => C.R.code r ∩ C.U) := by
    have eqn (r : C.R.Condition) : C.R.code r ∩ C.U = C.R.code r \ (C.R.code r \ C.U) := by
      apply ZFSet.ext; intro z; simp only [ZFSet.mem_diff,ZFSet.mem_inter]; tauto
    simp_rw [eqn]; exact .diff .input ht
  have eqn (r : C.R.Condition) : prodCode C.P.code C.Q.code (C.iso r) =
      ZFSet.pair (C.R.code r ∩ C.U) (C.R.code r \ C.U) := by
    change ZFSet.pair (C.P.code (C.restrict r).1) (C.Q.code (C.restrict r).2) = _
    rw [C.restrict_fst,C.restrict_snd]
  change ZFSet.range (fun r => ZFSet.pair _ (prodCode _ _ (C.iso r))) ∈ N
  simp_rw [eqn]
  exact C.model.termImage_mem (C.R.range_code ▸ hR) (.pair .input (.pair hi ht))

theorem factors_mem (hR : C.R.carrier ∈ N) : C.P.carrier ∈ N ∧ C.Q.carrier ∈ N := by
  have H : ZFSet.range (prodCode C.P.code C.Q.code ∘ C.iso) ∈ N := by
    simpa only [graphRange_graph] using C.model.graphRange_mem (C.iso_graph_mem hR)
  have eqn : ZFSet.range (prodCode C.P.code C.Q.code ∘ C.iso) = ZFSet.prod C.P.carrier C.Q.carrier := by
    rw [← C.P.range_code,← C.Q.range_code,← range_prodCode]
    apply ZFSet.ext; intro z; simp only [ZFSet.mem_range,Function.comp_apply]
    exact ⟨fun ⟨r,h⟩ => ⟨C.iso r,h⟩,fun ⟨p,h⟩ => ⟨C.iso.symm p,by simpa using h⟩⟩
  have hprod := eqn ▸ H
  have hrange : ZFSet.range (prodCode C.P.code C.Q.code) ∈ N := by
    simpa only [range_prodCode,C.P.range_code,C.Q.range_code] using hprod
  constructor
  · have h := C.model.termImage_mem hrange (Term.first Term.input)
    have eqn : ZFSet.range (fun p : C.P.Condition × C.Q.Condition => firstCoord (prodCode C.P.code C.Q.code p)) = C.P.carrier := by
      apply ZFSet.ext; intro z; rw [ZFSet.mem_range]; simp only [prodCode,firstCoord_pair]
      exact ⟨fun ⟨p,h⟩ => h ▸ C.P.code_mem p.1,fun hz => ⟨(C.P.ofMem z hz,⊤),C.P.code_ofMem z hz⟩⟩
    exact eqn ▸ h
  · have h := C.model.termImage_mem hrange (Term.second Term.input)
    have eqn : ZFSet.range (fun p : C.P.Condition × C.Q.Condition => secondCoord (prodCode C.P.code C.Q.code p)) = C.Q.carrier := by
      apply ZFSet.ext; intro z; rw [ZFSet.mem_range]; simp only [prodCode,secondCoord_pair]
      exact ⟨fun ⟨p,h⟩ => h ▸ C.Q.code_mem p.2,fun hz => ⟨(⊤,C.Q.ofMem z hz),C.Q.code_ofMem z hz⟩⟩
    exact eqn ▸ h

end Cut
end
end Levy
