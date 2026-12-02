import StationaryPH.Forcing.BooleanCompleteness

namespace Forcing.BooleanLift
open Set Cardinal Extraction Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {κ : Cardinal.{u}} {M N : Set ZFSet.{u}} {P Q R : Type u}
    [PartialOrder P] [OrderTop P] [PartialOrder Q] [OrderTop Q] [PartialOrder R] [OrderTop R]
    (A : BooleanLift κ M N P Q R)

/-- For M[G] closed under sequences of length < μ, the Boolean map preserves unions of length < μ. -/
theorem union_value {μ : Cardinal.{u}} (hμ : μ ≤ κ) (hW : ClosedSequences A.W μ)
    {J : Type u} (hJ : #J < μ) (f : J → A.algebra) :
    ∃ a : A.algebra, a.1 = ⋃ i, (f i).1 ∧ A.seedValue a = ⨆ i, A.seedValue (f i) := by
  let δ := (#J).ord
  have hδ : δ < μ.ord := Cardinal.ord_lt_ord.2 hJ
  obtain ⟨e⟩ : Nonempty (δ.toType ≃ J) := Cardinal.eq.mp (mk_ord_toType _)
  let t := Ordinal.principalSegToType (hδ.trans_le (Cardinal.ord_le_ord.2 hμ))
  have hg := hW δ hδ (fun j => subsetCode (vertex κ) (f (e j)).1) (fun j => (f (e j)).2)
  obtain ⟨a,hv,ha⟩ := A.union_value_le t.top t ordinalValue ordinalValue_injective (ordinalValue_principal t) t.lt_top
    (fun _ => t.mem_range_of_rel_top) (f ∘ e) hg (⨆ i, A.seedValue (f i)) (fun i => le_iSup (fun j => A.seedValue (f j)) (e i))
  have e' : a.1 = ⋃ i, (f i).1 := by
    rw [ha]; ext x; simp only [mem_iUnion,Function.comp_apply]
    exact ⟨fun ⟨_,h⟩ => ⟨_,h⟩,fun ⟨i,h⟩ => ⟨e.symm i,by simpa using h⟩⟩
  refine ⟨a,e',le_antisymm hv (iSup_le fun i => OrderHomClass.mono A.seedHom (show f i ≤ a from ?_))⟩
  intro y hy
  rw [e']; exact mem_iUnion.2 ⟨i,hy⟩

theorem inter_value {μ : Cardinal.{u}} (hμ : μ ≤ κ) (hW : ClosedSequences A.W μ)
    {J : Type u} (hJ : #J < μ) (f : J → A.algebra) :
    ∃ a : A.algebra, a.1 = ⋂ i, (f i).1 ∧ A.seedValue a = ⨅ i, A.seedValue (f i) := by
  obtain ⟨a,ha,hv⟩ := A.union_value hμ hW hJ (fun j => (f j)ᶜ)
  refine ⟨aᶜ,?_,?_⟩
  · change a.1ᶜ = _
    rw [ha,compl_iUnion]; simp
  · rw [A.value_compl,hv,compl_iSup]; simp [A.value_compl]

end
end Forcing.BooleanLift
