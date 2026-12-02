import StationaryPH.Iteration.ExtendRows
import StationaryPH.Iteration.RowValues
import StationaryPH.Forcing.ConditionalTerm

namespace Threading.Material
open Set Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {K A : Type u} [LinearOrder K] [WellFoundedLT K] [AddCommGroup A]
private abbrev o := ordinalValue (K := K)
private abbrev Rows (θ : K) := (a : Iic θ) × Iio a.1
private def index {θ : K} (i : Rows θ) := ZFSet.pair (o i.1.1) (o i.2.1)
variable {M : Set ZFSet.{u}}

private theorem index_injective (θ : K) : Function.Injective (index (θ := θ)) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  obtain rfl : a = b := Subtype.ext (ordinalValue_injective (ZFSet.pair_inj.1 h).1)
  obtain rfl : x = y := Subtype.ext (ordinalValue_injective (ZFSet.pair_inj.1 h).2)
  rfl

private theorem indices_mem (W : ZFCMinus M) {θ : K} (ht : o θ ∈ M) :
    ZFSet.range (index (θ := θ)) ∈ M := by
  let box := ZFSet.prod (insert (o θ) (o θ)) (o θ)
  have hb : box ∈ M := W.prod_mem (W.insert_mem ht ht) ht
  have hs := W.sep_mem W.transitive (exSets (fun i a => exSets fun j x =>
    isPair (j (i (.inl ()))) (j a) x ⊓ isMem x (j a))) (fun z : Empty => z.elim) hb
    (fun z => ∃ a x, z = ZFSet.pair a x ∧ x ∈ a) (by
      intro z h
      simp only [realize_exSets,FirstOrder.Language.Formula.realize_inf,realize_isPair W.transitive,
        realize_isMem,extend,Sum.elim_inl,Sum.elim_inr]
      refine ⟨fun ⟨a,x,h⟩ => ⟨a.1,x.1,h⟩,?_⟩
      rintro ⟨a,x,e,hx⟩
      obtain ⟨b,hb',y,hy,eq⟩ := ZFSet.mem_prod.1 h
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.1 (eq.symm.trans e)
      exact ⟨⟨_,W.transitive (W.insert_mem ht ht) hb'⟩,⟨_,W.transitive ht hy⟩,e,hx⟩)
  convert hs using 1
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_range,ZFSet.mem_sep]
  constructor
  · rintro ⟨⟨a,x⟩,rfl⟩
    have ha : o a.1 ∈ insert (o θ) (o θ) := ZFSet.mem_insert_iff.2
      (a.2.lt_or_eq.symm.imp (congrArg o) ordinalValue_mem_of_lt)
    exact ⟨ZFSet.pair_mem_prod.2 ⟨ha,ordinalValue_mem_of_lt (x.2.trans_le a.2)⟩,_,_,rfl,ordinalValue_mem_of_lt x.2⟩
  · rintro ⟨h,_,_,rfl,hx⟩
    obtain ⟨ha,_⟩ := ZFSet.pair_mem_prod.1 h
    have el {b} (hb : b ∈ insert (o θ) (o θ)) : ∃ a : Iic θ, o a.1 = b := by
      rcases ZFSet.mem_insert_iff.1 hb with rfl|hb
      · exact ⟨⟨θ,le_rfl⟩,rfl⟩
      · obtain ⟨a,ha,rfl⟩ := mem_ordinalValue_iff.1 hb
        exact ⟨⟨a,ha.le⟩,rfl⟩
    obtain ⟨a,rfl⟩ := el ha
    obtain ⟨x,hxa,rfl⟩ := mem_ordinalValue_iff.1 hx
    exact ⟨⟨a,⟨x,hxa⟩⟩,rfl⟩

private def termRow {I : Type u} {v s a b x : I → ZFSet.{u}}
    (ss : Term M v s) (aa : Term M v a) (bb : Term M v b) (xx : Term M v x) :
    Term M v (fun i => rowValue (s i) (a i) (b i) (x i)) := (ss.fiber (aa.pair bb)).app xx

set_option maxHeartbeats 1200000 in
theorem extended_rows_mem (W : ZFCMinus M) (c : A ↪ ZFSet.{u}) (kM : ZFSet.range (o (K := K)) ∈ M)
    (zeroM : c 0 ∈ M) (subM : groupSub c ∈ M) (p : Paired K A) (s : Approx K A)
    (hs : s ≤ p.condition) (pr : threadRows c p.rows ∈ M) (sc : s.code (entryCoding c) ∈ M) :
    threadRows c (p.extendRows s hs) ∈ M := by
  classical
  let v := index (θ := s.height)
  let k := ZFSet.range (o (K := K))
  let newH := o s.height
  let oldH := o p.condition.height
  let X := s.code (entryCoding c)
  let Y := threadRows c p.rows
  have hm : newH ∈ M := W.transitive kM (ZFSet.mem_range.2 ⟨s.height,rfl⟩)
  have hn : oldH ∈ M := W.transitive kM (ZFSet.mem_range.2 ⟨p.condition.height,rfl⟩)
  have dom : ZFSet.range v ∈ M := indices_mem W hm
  have aT : Term M v (fun i => o i.1.1) := by simpa only [v,index,firstCoord_pair] using (Term.input (W := M) (v := v)).first
  have xT : Term M v (fun i => o i.2.1) := by simpa only [v,index,secondCoord_pair] using (Term.input (W := M) (v := v)).second
  let top (i : Rows s.height) := if o i.1.1 ∈ newH then rowValue X (o i.1.1) newH (o i.2.1) else c 0
  have topT : Term M v top := Term.ite_mem W.separationReplacement (index_injective _) dom aT (.param hm)
    (termRow (.param sc) aT (.param hm) xT) (.param zeroM)
  have topEq (i : Rows s.height) : top i = c (-topThread s.rows i.1 i.2) := by
    by_cases h : i.1.1 < s.height
    · simp only [top,newH,ordinalValue_mem,if_pos h,topThread,dif_pos h,Pi.neg_apply,neg_neg]
      exact rowValue_code c s i.1 ⟨_,le_rfl⟩ h i.2
    · simp only [top,newH,ordinalValue_mem,if_neg h,topThread,dif_neg h,Pi.zero_apply,neg_zero]
  let old (i : Rows s.height) := rowValue Y (o i.1.1) k (o i.2.1)
  have oldT : Term M v old := termRow (.param pr) aT (.param kM) xT
  let b (i : Rows s.height) := rowValue X oldH newH (o i.2.1)
  let r (i : Rows s.height) := rowValue Y oldH k (o i.2.1)
  let minus (x y : ZFSet.{u}) := valueAt (groupSub c) (ZFSet.pair x y)
  let adj (i : Rows s.height) := if o i.2.1 ∈ oldH then minus (top i) (minus (b i) (r i)) else top i
  have adjT : Term M v adj := Term.ite_mem W.separationReplacement (index_injective _) dom xT (.param hn)
    ((Term.param subM).app (topT.pair ((Term.param subM).app
      ((termRow (.param sc) (.param hn) (.param hm) xT).pair (termRow (.param pr) (.param hn) (.param kM) xT))))) topT
  let val (i : Rows s.height) := if oldH ∈ o i.1.1 then adj i else old i
  have valT : Term M v val := Term.ite_mem W.separationReplacement (index_injective _) dom (.param hn) aT adjT oldT
  have eq (i : Rows s.height) : val i = c (-(p.extendRows s hs i.1 i.2)) := by
    by_cases newer : p.condition.height < i.1.1
    · have hh := newer.trans_le i.1.2
      simp only [val,oldH,ordinalValue_mem,if_pos newer,Paired.extendRows,dif_neg (not_le_of_gt newer)]
      by_cases hx : i.2.1 < p.condition.height
      · simp only [adj,oldH,ordinalValue_mem,if_pos hx,Paired.correction,dif_pos hx,topEq]
        have beq : b i = c (s.rows ⟨_,hs.height⟩ ⟨_,le_rfl⟩ hh ⟨i.2.1,hx⟩) :=
          rowValue_code c s ⟨p.condition.height,hs.height⟩ ⟨s.height,le_rfl⟩ hh ⟨i.2.1,hx⟩
        have req : r i = c (-p.rows ⟨_,le_rfl⟩ ⟨i.2.1,hx⟩) := rowValue_thread c p.rows ⟨p.condition.height,le_rfl⟩ ⟨i.2.1,hx⟩
        rw [beq,req]
        simp only [minus,groupSub_value,show topThread s.rows ⟨p.condition.height,hs.height⟩ = _ from dif_pos hh,Pi.neg_apply]
        congr 1
        abel
      · simp only [adj,oldH,ordinalValue_mem,if_neg hx,Paired.correction,dif_neg hx,zero_add,topEq]
    · have le := le_of_not_gt newer
      simp only [val,oldH,ordinalValue_mem,if_neg newer,Paired.extendRows,dif_pos le]
      exact rowValue_thread c p.rows ⟨_,le⟩ i.2
  have out := W.termImage_mem dom ((aT.pair (.param kM)).pair (xT.pair valT))
  simpa only [eq] using out

end
end Threading.Material
