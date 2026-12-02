import StationaryPH.Square.Hierarchy

namespace Square.Jensen
open Set Forcing Forcing.SetFormula FirstOrder
open Constructible (ordinal mem_ordinal)
universe u
noncomputable section

private def rudHierarchy : Hierarchy.{u} where
  next a x := x ∈ rud a
  formula x a := memRudF.{u} x a
  realize_formula {_} hw closed {_} ρ x a := realize_memRudF hw closed ρ x a
  next_mem {_} hw closed {_ _} ha hx := closure_least closed (a := Insert.insert _ _) (fun _ hh =>
    (ZFSet.mem_insert_iff.1 hh).elim (fun e => e ▸ ha) (hw ha)) hx
  level := level
  mem_iff := mem_level

/-- The formula y = Jᵢ, with a material graph of the hierarchy below i. -/
def levelF {α : Type} (i y : α) : Fml α := rudHierarchy.{u}.levelF i y

def levelGraph (α : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.range (fun β : Iio α => ZFSet.pair (ordinal β.1) (level β.1))

theorem edge_levelGraph {α β : Ordinal.{u}} {y : ZFSet.{u}} :
    ZFSet.pair (ordinal β) y ∈ levelGraph α ↔ β < α ∧ y = level β := rudHierarchy.edge_levelGraph

theorem eq_level_of_realize {W : Set ZFSet.{u}} (hw : Transitive W) (closed : Closed W)
    {ι : Type} (ρ : ι → W) {i y : ι} {α : Ordinal.{u}} (hi : (ρ i).1 = ordinal α)
    (h : (levelF.{u} i y).Realize ρ) : (ρ y).1 = level α := rudHierarchy.eq_level_of_realize hw closed ρ hi h

theorem realize_levelF_of_graph {W : Set ZFSet.{u}} (hw : Transitive W) (closed : Closed W)
    {ι : Type} (ρ : ι → W) {i y : ι} {α : Ordinal.{u}} (hi : (ρ i).1 = ordinal α) (hg : levelGraph α ∈ W)
    (hy : (ρ y).1 = level α) : (levelF.{u} i y).Realize ρ := rudHierarchy.realize_levelF_of_graph hw closed ρ hi hg hy

private theorem subset_separation {ι : Type} (p : ι → Constructible.universeL.{u}) {s : ZFSet.{u}}
    (h : s.toSet ⊆ Constructible.universeL.{u}) (φ : Fml (Unit ⊕ ι))
    (hf : ∀ z : Constructible.universeL, φ.Realize (Sum.elim (fun _ => z) p) ↔ z.1 ∈ s) :
    s ∈ Constructible.universeL := by
  obtain ⟨β,hβ⟩ := Constructible.stage_for (fun x : s.toSet => (⟨x.1,h x.2⟩ : Constructible.universeL))
  have hs := Constructible.separation.sep_mem Constructible.universeL_transitive φ p
    (Constructible.level_mem_universeL β) (· ∈ s) (fun z hz => hf ⟨z,Constructible.universeL_transitive (Constructible.level_mem_universeL β) hz⟩)
  have e : (Constructible.level β).sep (· ∈ s) = s := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_sep]; exact ⟨And.right,fun h => ⟨hβ ⟨z,h⟩,h⟩⟩
  exact e ▸ hs

private theorem level_constructible (α : Ordinal.{u}) :
    levelGraph α ∈ Constructible.universeL ∧ level α ∈ Constructible.universeL := by
  let W := Constructible.universeL.{u}
  have tr : Transitive W := Constructible.universeL_transitive.{u}
  have closed : Closed W := closed_of_zfMinus Constructible.zfMinus.{u}
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    let A : W := ⟨ordinal α,Constructible.ordinal_mem_universeL _⟩
    have hg : levelGraph α ∈ W := by
      let φ : Fml (Unit ⊕ Unit) := exIn (Sum.inr ()) fun l i => exSets fun m y =>
        isPair (m (l (Sum.inl ()))) (m i) y ⊓ levelF.{u} (m i) y
      apply subset_separation (fun _ => A) _ φ
      · intro z
        simp only [φ,realize_exIn tr,realize_exSets,Language.Formula.realize_inf,realize_isPair tr,
          extend,Sum.elim_inl,Sum.elim_inr,levelGraph,ZFSet.mem_range,exists_prop]
        constructor
        · rintro ⟨i,hi,y,he,hy⟩
          obtain ⟨β,hβ,rfl⟩ := mem_ordinal.1 hi
          have eq := eq_level_of_realize tr closed _ rfl hy
          exact ⟨⟨β,hβ⟩,he.symm ▸ congrArg (ZFSet.pair (ordinal β)) eq.symm⟩
        · rintro ⟨β,h⟩
          let y : W := ⟨level β.1,(ih β.1 β.2).2⟩
          exact ⟨ordinal β.1,mem_ordinal.2 ⟨β.1,β.2,rfl⟩,y,h.symm,realize_levelF_of_graph tr closed _ rfl (ih β.1 β.2).1 rfl⟩
      · intro z hz
        obtain ⟨β,rfl⟩ := ZFSet.mem_range.1 hz
        exact closed.pairCode (Constructible.ordinal_mem_universeL _) (ih β.1 β.2).2
    refine ⟨hg,?_⟩
    let p : Bool → W := Bool.rec A ⟨levelGraph α,hg⟩
    apply subset_separation p _ (rudHierarchy.rowF (Sum.inr true) (Sum.inr false) (Sum.inl ()))
    · intro z; exact (rudHierarchy.realize_rowF tr closed _ _ _ _).trans (rudHierarchy.graph_stage le_rfl z.1).symm
    · intro z hz
      obtain ⟨β,hβ,h⟩ := mem_level.1 hz
      exact rud_subset_universeL (ih β hβ).2 h

/-- Every J-level is constructible. -/
theorem level_mem_universeL (α : Ordinal.{u}) : level α ∈ Constructible.universeL :=
  (level_constructible α).2

/-- The first-order definition of the J-hierarchy in L. -/
theorem realize_levelF_in_L {ι : Type} (ρ : ι → Constructible.universeL.{u}) (i y : ι)
    {α : Ordinal.{u}} (hi : (ρ i).1 = ordinal α) : (levelF.{u} i y).Realize ρ ↔ (ρ y).1 = level α :=
  ⟨eq_level_of_realize Constructible.universeL_transitive (closed_of_zfMinus Constructible.zfMinus) ρ hi,
   realize_levelF_of_graph Constructible.universeL_transitive (closed_of_zfMinus Constructible.zfMinus) ρ hi (level_constructible α).1⟩

end
end Square.Jensen
