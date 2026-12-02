import StationaryPH.Iteration.CyclicCodes

namespace Threading.GroupIn.Cyclic
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets Levy Presentation
universe u
noncomputable section
open scoped Classical
variable {V : Set ZFSet.{u}} (W : ZFCMinus V) (pw : HasPowerSet V)
include W pw

theorem indices_mem : ZFSet.range indexCode.{u} ∈ V := by
  let Q := naturals W
  have h := indexPred Q W pw (n := ULift.down) Term.input
  have eq : subsetCode Q.code {n | n.down = 0 ∨ n.down.Prime} = ZFSet.range indexCode.{u} := by
    ext z; rw [mem_subsetCode,ZFSet.mem_range]
    exact ⟨fun ⟨i,hi,e⟩ => ⟨⟨⟨i.down,hi⟩⟩,e⟩,fun ⟨i,e⟩ => ⟨⟨i.down.val⟩,i.down.prop,e⟩⟩
  exact eq ▸ h

theorem cells_mem : cells indexCode.{u} fiberCode ∈ V := by
  let Q := naturals W
  let D := Q.prod Q W
  let n (x : N.{u} × N.{u}) := x.1.down
  let a (x : N.{u} × N.{u}) := x.2.down
  have tn : D.NatTerm n := Q.left Q W
  have ta : D.NatTerm a := Q.right Q W
  let B (x : N.{u} × N.{u}) := (n x=0 ∨ (n x).Prime) ∧ (n x=0 ∨ a x < n x)
  have H : D.Pred B := D.andPred W (indexPred D W pw tn) (D.orPred W (D.eqNat W tn (.param (nat_mem W 0))) (D.ltNat W ta tn))
  have e : subsetCode D.code {x | B x} = cells indexCode.{u} fiberCode := by
    ext z; rw [mem_subsetCode,cells,ZFSet.mem_range]
    constructor
    · rintro ⟨x,h,rfl⟩
      obtain ⟨b,hb⟩ := (numberCode_range (n x) (a x)).2 h.2
      let i : Index.{u} := ⟨⟨n x,h.1⟩⟩
      exact ⟨⟨i,⟨b⟩⟩,congrArg (ZFSet.pair (natCode (n x))) (congrArg natCode hb)⟩
    · rintro ⟨⟨i,b⟩,rfl⟩
      exact ⟨(⟨i.down.val⟩,⟨numberCode _ b.down⟩),⟨i.down.prop,(numberCode_range _ _).1 ⟨b.down,rfl⟩⟩,rfl⟩
  exact e ▸ H

theorem subtraction_mem : familySub indexCode.{u} fiberCode ∈ V := by
  let Q := naturals W
  let A := Q.prod Q W
  let K := Q.prod A W
  let D := K.prod Q W
  let n (x : (N.{u} × (N.{u} × N.{u})) × N.{u}) := x.1.1.down
  let a (x : (N.{u} × (N.{u} × N.{u})) × N.{u}) := x.1.2.1.down
  let b (x : (N.{u} × (N.{u} × N.{u})) × N.{u}) := x.1.2.2.down
  let c (x : (N.{u} × (N.{u} × N.{u})) × N.{u}) := x.2.down
  let t := Term.input (W := V) (v := D.code)
  have tn : D.NatTerm n := by simpa only [n,D,K,A,Q,prod_code,firstCoord_pair,naturals_code] using t.first.first
  have ta : D.NatTerm a := by simpa only [a,D,K,A,Q,prod_code,firstCoord_pair,secondCoord_pair,naturals_code] using t.first.second.first
  have tb : D.NatTerm b := by simpa only [b,D,K,A,Q,prod_code,firstCoord_pair,secondCoord_pair,naturals_code] using t.first.second.second
  have tc : D.NatTerm c := K.right Q W
  let B (x : (N.{u} × (N.{u} × N.{u})) × N.{u}) := (n x=0 ∨ (n x).Prime) ∧
    (∃ f g : ZMod (n x), numberCode _ f = a x ∧ numberCode _ g = b x ∧ numberCode _ (f-g) = c x)
  have h : D.Pred B := D.andPred W (indexPred D W pw tn) (diffPred D W pw tn ta tb tc)
  have eq : subsetCode D.code {x | B x} = familySub indexCode.{u} fiberCode := by
    ext z; rw [mem_subsetCode,familySub,graph,ZFSet.mem_range]
    constructor
    · rintro ⟨x,⟨hn,f,g,hf,hg,hfg⟩,rfl⟩
      let i : Index.{u} := ⟨⟨n x,hn⟩⟩
      refine ⟨⟨i,⟨f⟩,⟨g⟩⟩,?_⟩
      change ZFSet.pair (ZFSet.pair (natCode (n x)) (ZFSet.pair (natCode (numberCode _ f)) (natCode (numberCode _ g)))) (natCode (numberCode _ (f-g))) =
        ZFSet.pair (ZFSet.pair (natCode (n x)) (ZFSet.pair (natCode (a x)) (natCode (b x)))) (natCode (c x))
      rw [hf,hg,hfg]
    · rintro ⟨⟨i,f,g⟩,rfl⟩
      exact ⟨((⟨i.down.val⟩,⟨numberCode _ f.down⟩,⟨numberCode _ g.down⟩),⟨numberCode _ (f.down-g.down)⟩),
        ⟨i.down.prop,⟨f.down,g.down,rfl,rfl,rfl⟩⟩,rfl⟩
  exact eq ▸ h

theorem directSum_mem : Nonempty (GroupIn V (Π₀ i : Index.{u}, Fiber i)) :=
  directSum indexCode fiberCode W pw fiberCode_zero (indices_mem W pw) (cells_mem W pw) (subtraction_mem W pw)

end
end Threading.GroupIn.Cyclic
