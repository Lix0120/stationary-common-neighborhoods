import StationaryPH.Iteration.InternalPosets
import StationaryPH.Iteration.PairedInternalLimit

namespace Threading.Material
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {κ : Cardinal.{u}} {A : Type u} [AddCommGroup A]

/-- The equal-height suborder computed in M is <κ-closed in M. -/
theorem internalPaired_closed (c : A ↪ ZFSet.{u}) (W : ZFCMinus M) (hr : κ.IsRegular)
    (kM : Levy.ordinalSet κ ∈ M) (zeroM : c 0 ∈ M) :
    InternallyClosed M (fun p : InternalPaired (κ := κ) M c => pairedCode c p.1) κ := by
  intro δ _ hd f hg anti
  let t (i : δ.toType) := (f i).1
  let a (i : δ.toType) := (t i).condition.height
  have bound := Levy.upperBound hr ((mk_toType δ).trans_lt (lt_ord.1 hd)) a
  let S := {x : κ.ord.toType | ∀ i, a i < x}
  have hs : S.Nonempty := bound
  let η := wellFounded_lt.min S hs
  have high : η ∈ S := wellFounded_lt.min_mem _ hs
  have cof (x : κ.ord.toType) (hx : x < η) : ∃ j, x ≤ a j := by
    by_contra! h
    exact wellFounded_lt.not_lt_min S hs (show x ∈ S from h) hx
  have ran : ZFSet.range (pairedCode c ∘ t) ∈ M := by
    simpa only [graphRange_graph] using W.graphRange_mem hg
  obtain ⟨q,hm,_,below,_⟩ := paired_internal_limit c W kM zeroM t ran (fun _ _ h => anti h) η high cof
  exact ⟨⟨q,hm⟩,below⟩

/-- Every internal pair is obtained from an internal approximation and one taller
internal approximation whose last column gives its thread. -/
theorem internalPaired_representation (c : A ↪ ZFSet.{u}) (W : ZFCMinus M) (hr : ℵ₀ ≤ κ)
    (kM : Levy.ordinalSet κ ∈ M) (zeroM : c 0 ∈ M) (p : InternalPaired (κ := κ) M c) :
    ∃ z : OldPair κ.ord.toType A, z.1.1.code (entryCoding c) ∈ M ∧ z.1.2.code (entryCoding c) ∈ M ∧ boundedPair z = p.1 := by
  letI := Cardinal.noMaxOrder hr
  let t (_ : PUnit.{u+1}) := p.1
  let S := Set.Ioi p.1.condition.height
  have hs : S.Nonempty := exists_gt _
  let η := wellFounded_lt.min S hs
  have high : p.1.condition.height < η := wellFounded_lt.min_mem _ hs
  have cof (x : κ.ord.toType) (hx : x < η) : ∃ j : PUnit.{u+1}, x ≤ (t j).condition.height :=
    ⟨.unit,le_of_not_gt (fun h => wellFounded_lt.not_lt_min S hs h hx)⟩
  have ran : ZFSet.range (pairedCode c ∘ t) ∈ M := by
    have eq : ZFSet.range (pairedCode c ∘ t) = ({pairedCode c p.1} : ZFSet.{u}) := by
      apply ZFSet.ext; intro z; rw [ZFSet.mem_range,ZFSet.mem_singleton]
      exact ⟨fun ⟨_,he⟩ => he.symm,fun h => ⟨.unit,h.symm⟩⟩
    rw [eq]; exact W.insert_mem p.2 W.empty_mem
  obtain ⟨q,hm,eq,below,last⟩ := paired_internal_limit c W kM zeroM t ran (fun _ _ _ => le_rfl) η (fun _ => high) cof
  have lt : p.1.condition.height < q.condition.height := high.trans_eq eq.symm
  let z : OldPair κ.ord.toType A := ⟨(p.1.condition,q.condition),(below .unit).condition,lt⟩
  refine ⟨z,(InternalPaired.projection c W p).2,(InternalPaired.projection c W ⟨q,hm⟩).2,?_⟩
  have row (a : Iic p.1.condition.height) : (boundedPair z).rows a = p.1.rows a := by
    have ha := a.2.trans_lt lt
    have he := last ⟨a.1,ha⟩
    change topThread q.condition.rows ⟨a.1,a.2.trans lt.le⟩ = _
    simpa only [topThread,dif_pos ha,he,neg_neg] using (below PUnit.unit).rows a
  exact le_antisymm (Paired.Extends.mk (le_refl p.1.condition) row) (Paired.Extends.mk (le_refl p.1.condition) (fun a => (row a).symm))

end
end Threading.Material
