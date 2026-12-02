import StationaryPH.Levy.Bounded
import StationaryPH.Levy.Separative

namespace Levy
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section

def groundPoset (ν κ : Cardinal.{u}) (hν : ℵ₀ ≤ ν) : Poset.{u} :=
  ⟨Embedding.ground (ν := ν) (κ := κ),mem_carrier.2 ⟨trivial,Valid.empty (aleph0_pos.trans_le hν) _ _⟩⟩

variable {ν κ : Cardinal.{u}} {hν : ℵ₀ ≤ ν}
local notation "D" => groundPoset ν κ hν

theorem ground_valid (p : (D).Condition) : Valid ν (ordinalSet ν) (ordinalSet κ) ((D).code p) :=
  (mem_carrier.1 ((D).code_mem p)).2

def firstOrdinal (z : ZFSet.{u}) := firstCoord (firstCoord z)
@[simp] theorem firstOrdinal_tag (a i b : ZFSet.{u}) : firstOrdinal (tag a i b) = a := by simp [firstOrdinal,tag]

def Below (a : κ.ord.toType) (p : (D).Condition) : Prop := ∀ z ∈ (D).code p, firstOrdinal z ∈ ordinalValue a

theorem below_iff (a : κ.ord.toType) (p : (D).Condition) :
    Below a p ↔ Valid ν (ordinalSet ν) (ordinalValue a) ((D).code p) := by
  have hv := ground_valid p
  constructor
  · intro H
    refine ⟨hv.small,?_,hv.functional⟩; intro z hz
    obtain ⟨b,_,hl,i,hi,c,hc,rfl⟩ := hv.entry _ hz
    exact ⟨b,by simpa using H _ hz,hl,i,hi,c,hc,rfl⟩
  · intro H z hz
    obtain ⟨b,hb,_,i,_,c,_,rfl⟩ := H.entry _ hz
    simpa using hb

theorem below_mono {a b : κ.ord.toType} (h : a < b) {p : (D).Condition} (hp : Below a p) : Below b p :=
  fun z hz => ((ordinalSet_isOrdinal κ).mem (ZFSet.mem_range.2 ⟨b,rfl⟩)).mem_trans (hp z hz) (ordinalValue_mem_of_lt h)

theorem below_some (hk : κ.IsRegular) (hlt : ν < κ) (p : (D).Condition) : ∃ a, Below a p := by
  obtain ⟨a,ha,H⟩ := (ground_valid p).bounded hk hlt
  obtain ⟨b,rfl⟩ := ZFSet.mem_range.1 ha
  exact ⟨b,(below_iff b p).2 H⟩

theorem below_le_stage (a : κ.ord.toType) :
    #{p : (D).Condition // Below a p} ≤ size (stage (D).carrier ν (ordinalValue a)) := by
  let S := stage (D).carrier ν (ordinalValue a)
  let f (i : {p : (D).Condition // Below a p}) : S.toSet :=
    ⟨(D).code i.1,ZFSet.mem_sep.2 ⟨(D).code_mem _,(below_iff a _).1 i.2⟩⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext ((D).code_injective (congrArg (fun z : S.toSet => z.1) h))
  exact mk_le_of_injective ((equivShrink _).injective.comp hi)

theorem below_small (hk : κ.IsInaccessible) (hlt : ν < κ) (a : κ.ord.toType) :
    #{p : (D).Condition // Below a p} < κ :=
  (below_le_stage a).trans_lt (size_stage_lt hk hlt (ZFSet.mem_range.2 ⟨a,rfl⟩) _)

theorem upperBound {μ : Cardinal.{u}} (hm : μ.IsRegular) {I : Type u} (hs : #I < μ) (f : I → μ.ord.toType) :
    ∃ a, ∀ i, f i < a := by
  have h : #(range f) < (Ordinal.type ((· < ·) : μ.ord.toType → _ → Prop)).cof := by
    rw [Ordinal.type_toType,hm.cof_eq]
    exact mk_range_le.trans_lt hs
  obtain ⟨a,ha⟩ := Ordinal.lt_cof_type h
  exact ⟨a,fun i => ha _ ⟨i,rfl⟩⟩

abbrev Compatible (p q : (D).Condition) := ∃ r, r ≤ p ∧ r ≤ q

theorem compatible_of_agreement (p q : (D).Condition)
    (ha : ∀ k x y, ZFSet.pair k x ∈ (D).code p → ZFSet.pair k y ∈ (D).code q → x = y) : Compatible p q := by
  let t := (D).code p ∪ (D).code q
  have h : Valid ν (ordinalSet ν) (ordinalSet κ) t := by
    refine ⟨(size_union_le _ _).trans_lt (add_lt_of_lt hν (ground_valid p).small (ground_valid q).small),?_,?_⟩
    · intro z hz
      exact (ZFSet.mem_union.1 hz).elim ((ground_valid p).entry z) ((ground_valid q).entry z)
    · intro k x y hx hy
      rcases ZFSet.mem_union.1 hx with hx|hx <;> rcases ZFSet.mem_union.1 hy with hy|hy
      · exact (ground_valid p).functional _ _ _ hx hy
      · exact ha _ _ _ hx hy
      · exact (ha _ _ _ hy hx).symm
      · exact (ground_valid q).functional _ _ _ hx hy
  let r := (D).ofMem t (mem_carrier.2 ⟨Set.mem_univ _,h⟩)
  have hr : (D).code r = t := (D).code_ofMem _ _
  exact ⟨r,fun _ hz => hr ▸ ZFSet.mem_union.2 (Or.inl hz),fun _ hz => hr ▸ ZFSet.mem_union.2 (Or.inr hz)⟩

end
end Levy
