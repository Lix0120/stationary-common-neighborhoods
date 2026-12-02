import StationaryPH.Iteration.MaterialIsomorphism

namespace Threading.Material
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {K A : Type u} [LinearOrder K] [WellFoundedLT K] [AddCommGroup A] (c : A ↪ ZFSet.{u})

theorem code_height (q : Approx K A) : sectionAt (q.code (entryCoding c)) ∅ = ordinalValue q.height := by
  apply ZFSet.ext; intro z; rw [mem_sectionAt,mem_ordinalValue_iff]
  constructor
  · intro h; obtain ⟨a,ha,he⟩ := mem_subsetCode.1 h
    cases a with
    | inl a => change ZFSet.pair ∅ (ordinalValue a) = _ at he; exact ⟨a,ha,(ZFSet.pair_inj.1 he).2⟩
    | inr t =>
      have hx := (ZFSet.pair_inj.1 he).1
      have hm : ({ordinalValue t.a} : ZFSet) ∈ ZFSet.pair (ordinalValue t.a) (ordinalValue t.b) := ZFSet.mem_pair.2 (.inl rfl)
      exact (ZFSet.not_mem_empty _ (hx ▸ hm)).elim
  · rintro ⟨a,h,rfl⟩; exact mem_subsetCode.2 ⟨Sum.inl a,h,rfl⟩

/-- The old condition together with a strict end extension. -/
abbrev OldPair (K A : Type u) [LinearOrder K] [AddCommGroup A] :=
  {p : Approx K A × Approx K A // p.2 ≤ p.1 ∧ p.1.height < p.2.height}

def boundedPair (p : OldPair K A) : Paired K A where
  condition := p.1.1
  rows := restrictOne (Iic_subset_Iic.2 p.2.2.le) (topThread p.1.2.rows)
  thread := by
    intro a b h
    rw [← p.2.1.rows a b h]
    exact topThread_trivializes _ p.1.2.coherent ⟨a.1,a.2.trans p.2.2.le⟩ ⟨b.1,b.2.trans p.2.2.le⟩ h

omit [WellFoundedLT K] in
theorem boundedPair_onto [NoMaxOrder K] : Function.Surjective (boundedPair (K := K) (A := A)) := by
  intro p
  obtain ⟨δ,hd⟩ := exists_gt p.condition.height
  let Ψ : One (Iic δ) A := extendOne p.rows
  let Φ : Two (Iic δ) A := fun a b h => if hb : b.1 ≤ p.condition.height then
    p.condition.rows ⟨a.1,h.le.trans hb⟩ ⟨b.1,hb⟩ h else -Ψ a
  have ht : Trivializes Φ Ψ := by
    intro a b h
    by_cases hb : b.1 ≤ p.condition.height
    · simpa only [Φ,Ψ,extendOne,dif_pos hb,dif_pos (h.le.trans hb)] using p.thread ⟨a.1,h.le.trans hb⟩ ⟨b.1,hb⟩ h
    · simp only [Φ,dif_neg hb,rowClass_neg,show Ψ b = 0 by simp [Ψ,extendOne,hb],res_zero,rowClass_zero,zero_sub]
  let s : Approx K A := ⟨δ,Φ,ht.coherent⟩
  have old : s ≤ p.condition := ⟨hd.le,fun a b h => by change (if _ : b.1 ≤ p.condition.height then _ else _) = _; rw [dif_pos (show b.1 ≤ p.condition.height from b.2)]⟩
  let i : OldPair K A := ⟨(p.condition,s),old,hd⟩
  have eq (a : Iic p.condition.height) : (boundedPair i).rows a = p.rows a := by
    change topThread Φ ⟨a.1,a.2.trans hd.le⟩ = _
    simp [topThread,Φ,Ψ,extendOne,a.2.trans_lt hd,not_le.2 hd,show a.1 ≤ p.condition.height from a.2]
  exact ⟨i,le_antisymm (Paired.Extends.mk (le_refl p.condition) eq) (Paired.Extends.mk (le_refl p.condition) (fun a => (eq a).symm))⟩

def topEntries (p : OldPair K A) (u : K × K × A) : Prop := u.1 ≤ p.1.1.height ∧
  tag (ordinalValue u.1) (ordinalValue p.1.2.height) (ordinalValue u.2.1) (c u.2.2) ∈ p.1.2.code (entryCoding c)

def entryAtTop (u : K × K × A) := tag (ordinalValue u.1) (ZFSet.range (ordinalValue (K := K))) (ordinalValue u.2.1) (c u.2.2)

theorem topEntries_eq (p : OldPair K A) :
    subsetCode (entryAtTop c) {u | topEntries c p u} = threadRows c (boundedPair p).rows := by
  apply ZFSet.ext; intro z; rw [mem_subsetCode,threadRows,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨a,x,y⟩,⟨ha,hy⟩,rfl⟩
    obtain ⟨e,he,eq⟩ := mem_subsetCode.1 hy
    cases e with
    | inl b =>
      change ZFSet.pair ∅ _ = ZFSet.pair (ZFSet.pair (ordinalValue a) _) _ at eq
      have h : (∅ : ZFSet.{u}) = ZFSet.pair (ordinalValue a) (ordinalValue p.1.2.height) := (ZFSet.pair_inj.1 eq).1
      have hm : ({ordinalValue a} : ZFSet) ∈ ZFSet.pair (ordinalValue a) (ordinalValue p.1.2.height) := ZFSet.mem_pair.2 (.inl rfl)
      exact (ZFSet.not_mem_empty _ (h.symm ▸ hm)).elim
    | inr t =>
      obtain ⟨h₁,h₂⟩ := ZFSet.pair_inj.1 eq
      obtain rfl := ordinalValue_injective (ZFSet.pair_inj.1 h₁).1
      have hb := ordinalValue_injective (ZFSet.pair_inj.1 h₁).2
      obtain rfl := ordinalValue_injective (ZFSet.pair_inj.1 h₂).1
      obtain rfl := c.injective (ZFSet.pair_inj.1 h₂).2
      obtain ⟨bnd,val⟩ := he
      refine ⟨⟨⟨t.a,ha⟩,t.x⟩,?_⟩
      have old : t.a < p.1.2.height := ha.trans_lt p.2.2
      simp only [boundedPair,restrictOne,topThread,dif_pos old,Pi.neg_apply,neg_neg,entryAtTop]
      rcases t with ⟨a,b,hab,x,y⟩; change b = p.1.2.height at hb
      subst b; exact congrArg (fun y => tag (ordinalValue a) _ (ordinalValue x.1) (c y)) val
  · rintro ⟨⟨a,x⟩,rfl⟩
    have old : a.1 < p.1.2.height := a.2.trans_lt p.2.2
    let y := p.1.2.rows ⟨a.1,old.le⟩ ⟨p.1.2.height,le_rfl⟩ old x
    let t : TwoEntry K A := ⟨a.1,p.1.2.height,old,x,y⟩
    refine ⟨(a.1,x.1,y),⟨a.2,mem_subsetCode.2 ⟨Sum.inr t,⟨le_rfl,rfl⟩,rfl⟩⟩,?_⟩
    simp only [boundedPair,restrictOne,topThread,dif_pos old,Pi.neg_apply,neg_neg,entryAtTop,y]

end
end Threading.Material
