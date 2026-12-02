import StationaryPH.Iteration.PairedOrder
import StationaryPH.Threading.Paired

namespace Threading.Material
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {K A J : Type u} [LinearOrder K] [WellFoundedLT K] [AddCommGroup A] [LinearOrder J]
variable {M : Set ZFSet.{u}}

omit [WellFoundedLT K] in
/-- Extension to a height η strictly above the
chain, with zero top row and φ(a,η) = -ψ(a). -/
private theorem zeroTop (f : J → Paired K A) (anti : Antitone f) (η : K)
    (high : ∀ j, (f j).condition.height < η) :
    ∃ q : Paired K A, q.condition.height = η ∧ (∀ i, q ≤ f i) ∧
      q.rows ⟨q.condition.height,le_rfl⟩ = 0 ∧ ∀ a : Iio q.condition.height,
        q.condition.rows ⟨a.1,a.2.le⟩ ⟨q.condition.height,le_rfl⟩ a.2 = -q.rows ⟨a.1,a.2.le⟩ := by
  classical
  obtain ⟨p,hp,below⟩ := Paired.lower_at f anti η (fun j => (high j).le)
  let k := p.condition.height
  let ψ : One (Iic k) A := fun a => if a.1 = k then 0 else p.rows a
  let φ : Two (Iic k) A := fun a b ab => if b.1 = k then -ψ a else p.condition.rows a b ab
  have th : Trivializes φ ψ := by
    intro a b ab
    by_cases h : b.1 = k
    · simp only [φ,if_pos h,ψ,if_pos h,res_zero,rowClass_zero,zero_sub,rowClass_neg]
    · have ha : a.1 ≠ k := (ab.trans_le b.2).ne
      simpa only [φ,if_neg h,ψ,if_neg ha] using p.thread a b ab
  let q : Paired K A := ⟨⟨k,φ,th.coherent⟩,ψ,th⟩
  refine ⟨q,hp,?_,by simp [q,ψ],fun a => by simp [q,φ]⟩
  intro j
  have hj : (f j).condition.height < k := (high j).trans_eq hp.symm
  refine ⟨⟨hj.le,fun a b h => ?_⟩,fun a => ?_⟩
  · exact (if_neg (b.2.trans_lt hj).ne).trans ((below j).condition.rows a b h)
  · exact (if_neg (a.2.trans_lt hj).ne).trans ((below j).rows a)

private abbrev rowIndex (f : J → Paired K A) :=
  (j : J) × (a : Iic (f j).condition.height) × Iio a.1

private def threadEntry (c : A ↪ ZFSet.{u}) (f : J → Paired K A) (h : ZFSet.{u}) (i : rowIndex f) :=
  tag (ordinalValue i.2.1.1) h (ordinalValue i.2.2.1) (c (-(f i.1).rows i.2.1 i.2.2))

private def marks (η : K) := ZFSet.range fun x : Iio η => mark (ordinalValue x.1)

private def zeroRow (c : A ↪ ZFSet.{u}) (η : K) := ZFSet.range fun x : Iio η =>
  tag (ordinalValue η) (ZFSet.range (ordinalValue (K := K))) (ordinalValue x.1) (c 0)

private abbrev oldRows (c : A ↪ ZFSet.{u}) (f : J → Paired K A) :=
  ZFSet.sUnion (ZFSet.range fun j => (f j).condition.code (entryCoding c))

omit [LinearOrder J] in
private theorem mem_oldRows (c : A ↪ ZFSet.{u}) (f : J → Paired K A) (z : ZFSet.{u}) :
    z ∈ oldRows c f ↔ ∃ j, z ∈ (f j).condition.code (entryCoding c) := by
  rw [ZFSet.mem_sUnion]
  exact ⟨fun ⟨x,h,hz⟩ => by obtain ⟨j,rfl⟩ := ZFSet.mem_range.1 h; exact ⟨j,hz⟩,
    fun ⟨j,hz⟩ => ⟨_,ZFSet.mem_range.2 ⟨j,rfl⟩,hz⟩⟩

omit [LinearOrder J] in
private theorem limitRows (c : A ↪ ZFSet.{u}) (f : J → Paired K A) (q : Paired K A)
    (below : ∀ i, q ≤ f i) (zero : q.rows ⟨q.condition.height,le_rfl⟩ = 0)
    (cof : ∀ x < q.condition.height, ∃ j, x ≤ (f j).condition.height) :
    threadRows c q.rows = ZFSet.range (threadEntry c f (ZFSet.range (ordinalValue (K := K)))) ∪ zeroRow c q.condition.height := by
  apply ZFSet.ext; intro z; rw [threadRows,ZFSet.mem_range,ZFSet.mem_union]
  constructor
  · rintro ⟨⟨a,x⟩,rfl⟩
    rcases a.2.lt_or_eq with ha | ha
    · obtain ⟨j,hj⟩ := cof a.1 ha
      refine Or.inl (ZFSet.mem_range.2 ⟨⟨j,⟨a.1,hj⟩,x⟩,?_⟩)
      exact congrArg (fun y => tag _ _ _ (c (-y))) (congrFun ((below j).rows ⟨a.1,hj⟩) x).symm
    · have ae : a = ⟨q.condition.height,le_rfl⟩ := Subtype.ext ha
      subst a
      exact Or.inr (ZFSet.mem_range.2 ⟨x,by simp only [zero,Pi.zero_apply,neg_zero]⟩)
  · rintro (h|h)
    · obtain ⟨⟨j,a,x⟩,rfl⟩ := ZFSet.mem_range.1 h
      refine ⟨⟨⟨a.1,a.2.trans (below j).condition.height⟩,x⟩,?_⟩
      exact congrArg (fun y => tag _ _ _ (c (-y))) (congrFun ((below j).rows a) x)
    · obtain ⟨x,rfl⟩ := ZFSet.mem_range.1 h
      exact ⟨⟨⟨q.condition.height,le_rfl⟩,x⟩,by simp only [zero,Pi.zero_apply,neg_zero]⟩

omit [LinearOrder J] in
private theorem limitCondition (c : A ↪ ZFSet.{u}) (f : J → Paired K A) (q : Paired K A)
    (below : ∀ i, q ≤ f i) (strict : ∀ i, (f i).condition.height < q.condition.height)
    (last : ∀ a : Iio q.condition.height, q.condition.rows ⟨a.1,a.2.le⟩ ⟨q.condition.height,le_rfl⟩ a.2 = -q.rows ⟨a.1,a.2.le⟩)
    (cof : ∀ x < q.condition.height, ∃ j, x ≤ (f j).condition.height) :
    q.condition.code (entryCoding c) = marks q.condition.height ∪
      (oldRows c f ∪ ZFSet.range (threadEntry c f (ordinalValue q.condition.height))) := by
  apply ZFSet.ext; intro z; rw [ZFSet.mem_union,ZFSet.mem_union,mem_oldRows]
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_subsetCode.1 hz
    cases i with
    | inl x => exact Or.inl (ZFSet.mem_range.2 ⟨⟨x,hi⟩,rfl⟩)
    | inr t =>
      obtain ⟨hbd,hv⟩ := hi
      rcases hbd.lt_or_eq with h | h
      · obtain ⟨j,hj⟩ := cof t.b h
        refine Or.inr (Or.inl ⟨j,(val_mem_subsetCode (entryCoding c).injective).2 ?_⟩)
        exact ⟨hj,(congrFun ((below j).condition.rows ⟨t.a,t.lt.le.trans hj⟩ ⟨t.b,hj⟩ t.lt) t.x).symm.trans hv⟩
      · obtain ⟨a,b,ab,x,y⟩ := t
        change b = q.condition.height at h
        subst b
        obtain ⟨j,hj⟩ := cof a ab
        have eq := (congrFun (last ⟨a,ab⟩) x).symm.trans hv
        have r := congrFun ((below j).rows ⟨a,hj⟩) x
        refine Or.inr (Or.inr (ZFSet.mem_range.2 ⟨⟨j,⟨a,hj⟩,x⟩,?_⟩))
        exact congrArg (fun z => tag _ _ _ (c z)) ((congrArg Neg.neg r.symm).trans eq)
  · rintro (hz|h|hz)
    · obtain ⟨x,rfl⟩ := ZFSet.mem_range.1 hz
      exact mem_subsetCode.2 ⟨.inl x.1,x.2,rfl⟩
    · obtain ⟨j,hj⟩ := h
      exact (Approx.code_subset _).2 (below j).condition hj
    · obtain ⟨⟨j,a,x⟩,rfl⟩ := ZFSet.mem_range.1 hz
      have ha := a.2.trans_lt (strict j)
      let e : TwoEntry K A := ⟨a.1,q.condition.height,ha,x,-(f j).rows a x⟩
      refine mem_subsetCode.2 ⟨.inr e,⟨le_rfl,?_⟩,rfl⟩
      exact (congrFun (last ⟨a.1,ha⟩) x).trans (congrArg Neg.neg (congrFun ((below j).rows a) x))

private theorem rangeBelow (η : K) : ZFSet.range (fun i : Iio η => ordinalValue i.1) = ordinalValue η := by
  apply ZFSet.ext; intro x; rw [ZFSet.mem_range,mem_ordinalValue_iff]
  exact ⟨fun ⟨i,he⟩ => ⟨i.1,i.2,he⟩,fun ⟨i,hi,he⟩ => ⟨⟨i,hi⟩,he⟩⟩

/-- A paired condition in M at the first height above the old heights. -/
theorem paired_internal_limit (c : A ↪ ZFSet.{u}) (W : ZFCMinus M)
    (kM : ZFSet.range (ordinalValue (K := K)) ∈ M) (zeroM : c 0 ∈ M)
    (f : J → Paired K A) (chain : ZFSet.range (pairedCode c ∘ f) ∈ M) (anti : Antitone f)
    (η : K) (high : ∀ i, (f i).condition.height < η) (cof : ∀ x < η, ∃ j, x ≤ (f j).condition.height) :
    ∃ q : Paired K A, pairedCode c q ∈ M ∧ q.condition.height = η ∧ (∀ i, q ≤ f i) ∧
      ∀ a : Iio q.condition.height, q.condition.rows ⟨a.1,a.2.le⟩ ⟨q.condition.height,le_rfl⟩ a.2 = -q.rows ⟨a.1,a.2.le⟩ := by
  obtain ⟨q,hη,hq,zero,last⟩ := zeroTop f anti η high
  let h := q.condition.height
  have small (j) : (f j).condition.height < h := (high j).trans_eq hη.symm
  have cover (a : K) (ha : a < h) := cof a (ha.trans_eq hη)
  have hv := W.transitive kM (ZFSet.mem_range.2 ⟨h,rfl⟩)
  have dom : ZFSet.range (fun i : Iio h => ordinalValue i.1) ∈ M := (rangeBelow h).symm ▸ hv
  let t := Term.input (W := M) (v := pairedCode c ∘ f)
  have old : oldRows c f ∈ M := by
    apply W.union_mem
    simpa only [Function.comp_apply,pairedCode,firstCoord_pair] using W.termImage_mem chain t.first
  have rows := W.union_mem (W.termImage_mem chain t.second)
  let k := ZFSet.range (ordinalValue (K := K))
  have rr : ZFSet.range (threadEntry c f k) ∈ M := by
    have eq : ZFSet.sUnion (ZFSet.range (fun j => threadRows c (f j).rows)) = ZFSet.range (threadEntry c f k) := by
      apply ZFSet.ext; intro z; rw [ZFSet.mem_sUnion,ZFSet.mem_range]
      constructor
      · rintro ⟨a,ha,hz⟩
        obtain ⟨j,rfl⟩ := ZFSet.mem_range.1 ha
        obtain ⟨i,hi⟩ := ZFSet.mem_range.1 hz
        exact ⟨⟨j,i⟩,hi⟩
      · rintro ⟨⟨j,i⟩,hi⟩
        exact ⟨_,ZFSet.mem_range.2 ⟨j,rfl⟩,ZFSet.mem_range.2 ⟨i,hi⟩⟩
    rw [← eq]
    simpa only [Function.comp_apply,pairedCode,secondCoord_pair] using rows
  have newCol : ZFSet.range (threadEntry c f (ordinalValue h)) ∈ M := by
    let t := Term.input (W := M) (v := threadEntry c f k)
    simpa only [threadEntry,tag,firstCoord_pair,secondCoord_pair] using W.termImage_mem rr ((t.first.first.pair (.param hv)).pair t.second)
  have markM : marks h ∈ M := W.termImage_mem dom (Term.pair (.param W.empty_mem) .input)
  have zeroM' : zeroRow c h ∈ M := W.termImage_mem dom (Term.pair (.pair (.param hv) (.param kM)) (.pair .input (.param zeroM)))
  refine ⟨q,?_,hη,hq,last⟩
  apply W.pairCode_mem
  · change q.condition.code (entryCoding c) ∈ M
    rw [limitCondition c f q hq small last cover]
    exact union_mem_model W.separationReplacement markM (union_mem_model W.separationReplacement old newCol)
  · rw [limitRows c f q hq zero cover]
    exact union_mem_model W.separationReplacement rr zeroM'

end
end Threading.Material
