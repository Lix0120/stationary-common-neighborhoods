import StationaryPH.Levy.PartitionStatement

namespace Levy.Neighborhood
open Set Cardinal FirstOrder Extraction Extraction.InternalSets Forcing Forcing.SetFormula
universe u
noncomputable section
variable {α : Type} {M : Set ZFSet.{u}} {κ Λ μ : Cardinal.{u}}

private theorem code_subset {K : Type u} {v : K → ZFSet.{u}} (hv : Function.Injective v) (S B : Set K) :
    subsetCode v S ⊆ subsetCode v B ↔ S ⊆ B := by
  constructor
  · intro h x hx
    exact (val_mem_subsetCode hv).1 (h ((val_mem_subsetCode hv).2 hx))
  · intro h z hz
    obtain ⟨x,hx,rfl⟩ := mem_subsetCode.1 hz
    exact mem_subsetCode.2 ⟨x,h hx,rfl⟩

private theorem code_sub (B : Set κ.ord.toType) : subsetCode (vertex κ) B ⊆ ordinalSet κ := by
  intro z hz
  obtain ⟨x,_,rfl⟩ := mem_subsetCode.1 hz; exact ZFSet.mem_range.2 ⟨x,rfl⟩

private theorem code_size (B : Set κ.ord.toType) : size (subsetCode (vertex κ) B) = #B :=
  size_subsetCode ⟨_,ordinalValue_injective⟩ B

private theorem realize_witness (p : Neighborhood) (m : ZFCMinus M) (ρ : α → M) (k d r i b : α)
    (hk : (ρ k).1 = ordinalSet κ) (hd : (ρ d).1 = ordinalSet μ) (c : PairColoring κ.ord.toType Λ.ord.toType)
    (hr : (ρ r).1 = Coding.coloringGraphWith (vertex κ) (vertex Λ) c) (t : Λ.ord.toType)
    (hi : (ρ i).1 = vertex Λ t) (B : Set κ.ord.toType) (hb : (ρ b).1 = subsetCode (vertex κ) B) :
    (p.witness k d r i b).Realize ρ ↔
      ∀ S ⊆ B, #S < μ → subsetCode (vertex κ) S ∈ M → p.holds M c t B S := by
  rw [witness,Language.Formula.realize_inf,realize_isSubset m.transitive,realize_allSets]
  simp only [Language.Formula.realize_imp,Language.Formula.realize_inf,realize_isSubset m.transitive,hb,hk]
  constructor
  · intro h S hSB hs hm
    let s : M := ⟨_,hm⟩
    have small := (realize_sizeLTF m (extend ρ s) (.inr ()) (.inl d) hd).2 ((code_size S).symm ▸ hs)
    exact (p.realize_formula m (extend ρ s) (.inl k) (.inl r) (.inl i) (.inl b) (.inr ()) hk c hr t hi B S hb rfl).1
      (h.2 s ⟨hb.symm ▸ (code_subset ordinalValue_injective S B).2 hSB,small⟩)
  · intro H
    refine ⟨code_sub B,fun s ⟨hs,small⟩ => ?_⟩
    have hsub : s.val ⊆ subsetCode (vertex κ) B := hb ▸ hs
    obtain ⟨S,hS⟩ := exists_subsetCode_of_subset s.val (fun _ hz => code_sub B (hsub hz))
    have bound := (realize_sizeLTF m (extend ρ s) (.inr ()) (.inl d) hd).1 small
    change size s.val < μ at bound
    rw [hS,code_size] at bound
    apply (p.realize_formula m (extend ρ s) (.inl k) (.inl r) (.inl i) (.inl b) (.inr ()) hk c hr t hi B S hb hS).2
    exact H S ((code_subset ordinalValue_injective S B).1 (hS ▸ hsub)) bound (hS ▸ s.2)

/-- The exact first-order interpretation of the two partition principles in a transitive model. -/
theorem realize_principle (p : Neighborhood) (m : ZFCMinus M) (ρ : α → M) (k l d : α)
    (hk : (ρ k).1 = ordinalSet κ) (hl : (ρ l).1 = ordinalSet Λ) (hd : (ρ d).1 = ordinalSet μ) :
    (p.principle k l d).Realize ρ ↔
      ∀ c : PairColoring κ.ord.toType Λ.ord.toType, Coding.coloringGraphWith (vertex κ) (vertex Λ) c ∈ M →
        ∃ (t : Λ.ord.toType) (B : Set κ.ord.toType), subsetCode (vertex κ) B ∈ M ∧
          ∀ S ⊆ B, #S < μ → subsetCode (vertex κ) S ∈ M → p.holds M c t B S := by
  rw [principle,realize_allSets]
  simp only [Language.Formula.realize_imp,realize_pairColoringF m,realize_exIn m.transitive,realize_exSets,
    extend,Sum.elim_inr,Sum.elim_inl,hk,hl]
  constructor
  · intro H c hc
    let r : M := ⟨_,hc⟩
    obtain ⟨z,hz,b,hw⟩ := H r ((pairColorGraph_iff _).2 ⟨c,rfl⟩)
    obtain ⟨t,rfl⟩ := ZFSet.mem_range.1 hz
    let i : M := ⟨_,m.transitive (ρ l).2 (hl.symm ▸ hz)⟩
    let v := extend (extend (extend ρ r) i) b
    let k' : ((α ⊕ Unit) ⊕ Unit) ⊕ Unit := Sum.inl (Sum.inl (Sum.inl k))
    let d' : ((α ⊕ Unit) ⊕ Unit) ⊕ Unit := Sum.inl (Sum.inl (Sum.inl d))
    let r' : ((α ⊕ Unit) ⊕ Unit) ⊕ Unit := Sum.inl (Sum.inl (Sum.inr ()))
    let i' : ((α ⊕ Unit) ⊕ Unit) ⊕ Unit := Sum.inl (Sum.inr ())
    have Hsub := (Language.Formula.realize_inf.1 hw).1
    have sb : b.val ⊆ ordinalSet κ := hk ▸ (realize_isSubset m.transitive v (.inr ()) k').1 Hsub
    obtain ⟨B,hB⟩ := exists_subsetCode_of_subset b.val sb
    exact ⟨t,B,hB ▸ b.2,(p.realize_witness m v k' d' r' i' (.inr ()) hk hd c rfl t rfl B hB).1 hw⟩
  · intro H r hr
    obtain ⟨c,he⟩ := (pairColorGraph_iff _).1 hr
    obtain ⟨t,B,hB,H⟩ := H c (he ▸ r.2)
    have ht : vertex Λ t ∈ ordinalSet Λ := ZFSet.mem_range.2 ⟨t,rfl⟩
    let i : M := ⟨_,m.transitive (ρ l).2 (hl.symm ▸ ht)⟩
    let b : M := ⟨_,hB⟩
    refine ⟨_,ht,b,?_⟩
    exact (p.realize_witness m (extend (extend (extend ρ r) i) b)
      (.inl (.inl (.inl k))) (.inl (.inl (.inl d))) (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())
      hk hd c he t rfl B rfl).2 H

end
end Levy.Neighborhood
