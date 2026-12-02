import StationaryPH.Levy.ColoringFormula
import StationaryPH.Forcing.StationaryReflection

namespace Levy
open Set Cardinal FirstOrder Extraction Extraction.InternalSets Forcing Forcing.SetFormula
universe u
noncomputable section
variable {α : Type} {M : Set ZFSet.{u}} {κ Λ : Cardinal.{u}}

def stationaryWhere (k : α) (φ : Fml (α ⊕ Unit)) : Fml α := allSets fun i d =>
  (isClubSet d (i k)).imp (exIn d fun j z => φ.relabel (Sum.elim (j ∘ i) (fun _ => z)))

theorem realize_stationaryWhere (m : Transitive M) (ρ : α → M) (k : α) (φ : Fml (α ⊕ Unit))
    (hk : (ρ k).1 = ordinalSet κ) (S : Set κ.ord.toType)
    (hs : ∀ (x : κ.ord.toType) (hx : vertex κ x ∈ M), φ.Realize (extend ρ ⟨_,hx⟩) ↔ x ∈ S) :
    (stationaryWhere k φ).Realize ρ ↔ StationaryOver M S := by
  have hk' : (ρ k).1 = kappaSet κ := hk.trans (range_eq_subsetCode _)
  have rel (c z : M) : (extend (extend ρ c) z) ∘ (Sum.elim (Sum.inl ∘ Sum.inl) (fun _ : Unit => Sum.inr ())) = extend ρ z := by
    funext a; rcases a with a | ⟨⟩ <;> rfl
  simp only [stationaryWhere,realize_allSets,Language.Formula.realize_imp,realize_exIn m,
    Language.Formula.realize_relabel,rel,extend,Sum.elim_inr,Sum.elim_inl]
  constructor
  · intro H C hc hclub
    let d : M := ⟨_,hc⟩
    obtain ⟨z,hz,hφ⟩ := H d ((realize_club m (extend ρ d) (.inr ()) (.inl k) hk').2 ⟨C,rfl,hclub⟩)
    obtain ⟨x,hx,rfl⟩ := mem_subsetCode.1 hz
    exact ⟨x,(hs x (m hc hz)).1 hφ,hx⟩
  · intro H d hd
    obtain ⟨C,he,hC⟩ := (realize_club m (extend ρ d) (.inr ()) (.inl k) hk').1 hd
    obtain ⟨x,hx,hC'⟩ := H C (he ▸ d.2) hC
    have hz : vertex κ x ∈ d.1 := he.symm ▸ mem_subsetCode.2 ⟨x,hC',rfl⟩
    exact ⟨_,hz,(hs x (m d.2 hz)).2 hx⟩

theorem exists_subsetCode_of_subset (s : ZFSet.{u}) (h : s ⊆ ordinalSet κ) :
    ∃ S : Set κ.ord.toType, s = subsetCode (vertex κ) S := by
  let S := {x | vertex κ x ∈ s}
  refine ⟨S,ZFSet.ext fun z => ?_⟩
  rw [mem_subsetCode]
  exact ⟨fun hz => by obtain ⟨x,rfl⟩ := ZFSet.mem_range.1 (h hz); exact ⟨x,hz,rfl⟩,
    fun ⟨_,hz,e⟩ => e ▸ hz⟩

theorem size_subsetCode {K : Type u} (v : K ↪ ZFSet.{u}) (S : Set K) :
    size (subsetCode v S) = #S := size_range (v.injective.comp Subtype.val_injective)

def commonWhere (k r i b s : α) : Fml α :=
  stationaryWhere k ((isMem (Sum.inr ()) (Sum.inl b)) ⊓ allIn (Sum.inl s) fun j x =>
    pairColorF (j (Sum.inl r)) x (j (Sum.inr ())) (j (Sum.inl i)))

theorem realize_commonWhere (m : ZFCMinus M) (ρ : α → M) (k r i b s : α)
    (hk : (ρ k).1 = ordinalSet κ) (c : PairColoring κ.ord.toType Λ.ord.toType)
    (hr : (ρ r).1 = Coding.coloringGraphWith (vertex κ) (vertex Λ) c)
    (t : Λ.ord.toType) (hi : (ρ i).1 = vertex Λ t) (B S : Set κ.ord.toType)
    (hb : (ρ b).1 = subsetCode (vertex κ) B) (hS : (ρ s).1 = subsetCode (vertex κ) S) :
    (commonWhere k r i b s).Realize ρ ↔ StationaryOver M {y ∈ B | ∀ x ∈ S, y ∈ neighbors c t x} := by
  apply realize_stationaryWhere m.transitive _ _ _ hk
  intro y hy
  simp only [Language.Formula.realize_inf,realize_isMem,realize_allIn m.transitive,realize_pairColorF m,
    extend,Sum.elim_inl,Sum.elim_inr,hb,hS,hr,hi,val_mem_subsetCode ordinalValue_injective,Set.mem_setOf_eq]
  apply and_congr_right; intro _
  constructor
  · intro h x hx
    exact (Coding.edge_iff ordinalValue_injective ordinalValue_injective c t x y).1 (h _ (mem_subsetCode.2 ⟨x,hx,rfl⟩))
  · intro h z hz
    obtain ⟨x,hx,rfl⟩ := mem_subsetCode.1 hz
    exact (Coding.edge_iff ordinalValue_injective ordinalValue_injective c t x y).2 (h x hx)

end
end Levy
