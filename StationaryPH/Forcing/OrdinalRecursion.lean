import StationaryPH.Forcing.NameRecursion
import StationaryPH.Forcing.CheckNames
import StationaryPH.Forcing.ExtensionAxioms

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {M : Set ZFSet.{u}}

namespace DefinableOperation

private def indices (g : ZFSet.{u}) := ZFSet.range (fun z : g.toSet => firstCoord z.1)

private def indexOperation (m : ZFCMinus M) : OperationFormula M (fun _ g => indices g) :=
  operationOfMembership m (fun {_ g} _ hg => by
    have h := m.termImage_mem (v := groundElement g) ((range_groundElement g).symm ▸ hg) (Term.first Term.input)
    have e : indices g = ZFSet.range (fun i => firstCoord (groundElement g i)) := by
      apply ZFSet.ext; intro z; rw [indices,ZFSet.mem_range,ZFSet.mem_range]
      exact ⟨fun ⟨x,hx⟩ => ⟨equivShrink g.toSet x,by simpa [groundElement] using hx⟩,
        fun ⟨i,hi⟩ => ⟨(equivShrink g.toSet).symm i,hi⟩⟩
    exact e.symm ▸ h)
    (fun z _ g => exIn g fun j e => (coordOperation m false).formula (j z) e e)
    (fun ρ z a g => by
      simp only [realize_exIn m.transitive,(coordOperation m false).realize,extend,Sum.elim_inl,Sum.elim_inr]
      change (∃ x, ∃ _ : x ∈ (ρ g).val, (ρ z).val = firstCoord x) ↔ _
      rw [indices,ZFSet.mem_range]
      exact ⟨fun ⟨x,h,e⟩ => ⟨⟨x,h⟩,e.symm⟩,fun ⟨x,e⟩ => ⟨x.1,x.2,e.symm⟩⟩)

private def tagCode (_ : PUnit.{u+1}) : ZFSet.{u} := ∅

/-- The graph of the set recursion, restricted to members of a. -/
def recursionGraph (F : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (a : ZFSet.{u}) : ZFSet.{u} :=
  nameRecursion tagCode (fun _ g => ZFSet.pair (indices g) (F (indices g) g)) (check a)

theorem recursionGraph_mem {F : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} (op : DefinableOperation M F) (m : ZFCMinus M)
    {a : ZFSet.{u}} (ha : a ∈ M) : recursionGraph F a ∈ M := by
  let dom := ofFormula (indexOperation m)
  let op' := (ofFormula (pairOperation m)).comp dom (op.comp dom right)
  exact op'.nameRecursion_mem m tagCode (check a) (m.checkCode_mem tagCode m.empty_mem ha)

private theorem mem_recursionGraph {F : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} (a z : ZFSet.{u}) :
    z ∈ recursionGraph F a ↔ ∃ b ∈ a,
      ZFSet.pair (indices (recursionGraph F b)) (F (indices (recursionGraph F b)) (recursionGraph F b)) = z := by
  unfold recursionGraph
  rw [check_eq a,nameRecursion,ZFSet.mem_range]
  constructor
  · rintro ⟨i,he⟩
    exact ⟨_,((equivShrink a.toSet).symm i).2,he⟩
  · rintro ⟨b,hb,he⟩
    exact ⟨equivShrink a.toSet ⟨b,hb⟩,by simpa only [Equiv.symm_apply_apply] using he⟩

private theorem indices_recursionGraph (F : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (a : ZFSet.{u}) :
    indices (recursionGraph F a) = a := by
  induction a using ZFSet.inductionOn with
  | h a ih =>
    apply ZFSet.ext; intro z; rw [indices,ZFSet.mem_range]
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨b,hb,he⟩ := (mem_recursionGraph a x.1).1 x.2
      change firstCoord x.1 ∈ a
      rw [← he,firstCoord_pair,ih b hb]; exact hb
    · intro hz
      have he := (mem_recursionGraph (F := F) a _).2 ⟨z,hz,rfl⟩
      exact ⟨⟨_,he⟩,by simp [ih z hz]⟩

theorem recursionGraph_eq (F : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (a : ZFSet.{u}) :
    recursionGraph F a = graph (fun x : a.toSet => x.1) (fun x => F x.1 (recursionGraph F x.1)) := by
  apply ZFSet.ext; intro z; rw [mem_recursionGraph,graph,ZFSet.mem_range]; simp only [indices_recursionGraph]
  exact ⟨fun ⟨b,hb,he⟩ => ⟨⟨b,hb⟩,he⟩,fun ⟨b,he⟩ => ⟨b.val,b.prop,he⟩⟩

end DefinableOperation
end
end Forcing.SetFormula
