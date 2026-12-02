import StationaryPH.Iteration.ValidFamilies

namespace Threading.Material
open Set Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {K A : Type u} [LinearOrder K] [WellFoundedLT K] [AddCommGroup A] (c : A ↪ ZFSet.{u})
private abbrev idx := ordinalValue (K := K)
private abbrev dom (K : Type u) [LinearOrder K] [WellFoundedLT K] := ZFSet.range (ordinalValue (K := K))
private theorem height_le {i h : K} : AtHeight (idx i) (idx h) ↔ i ≤ h := by
  change (_ ∈ _ ∨ _ = _) ↔ _
  rw [ordinalValue_mem,ordinalValue_injective.eq_iff]
  exact ⟨fun h => h.elim le_of_lt Eq.le,LE.le.lt_or_eq⟩

theorem condition_code_at (p : Approx K A) (o : ZFSet.{u}) (ho : o.IsTransitive) (hh : idx p.height ∈ o) :
    Condition (p.code (entryCoding c)) o (ZFSet.range c) (groupSub c) := by
  have r := reads_code c p
  have below {b : ZFSet.{u}} (q : AtHeight b (idx p.height)) : b ∈ dom K := by
    rcases q with q | rfl
    · obtain ⟨k,_,rfl⟩ := mem_ordinalValue_iff.1 q; exact ZFSet.mem_range.2 ⟨_,rfl⟩
    · exact ZFSet.mem_range.2 ⟨_,rfl⟩
  have co := (coherent_iff c p.rows _ r).2 p.coherent
  refine ⟨idx p.height,hh,⟨⟨?_,?_⟩,?_⟩,fun b _ h => co b (below h) h⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_subsetCode.1 hz
    cases i with
    | inl a => exact Or.inl ⟨idx a,ordinalValue_mem.2 hi,rfl⟩
    | inr t =>
      obtain ⟨hb,_⟩ := hi
      exact Or.inr ⟨idx t.b,(height_le.2 hb).elim (fun h => ho.subset_of_mem hh h) (fun e => e ▸ hh),height_le.2 hb,idx t.a,ordinalValue_mem.2 t.lt,
        idx t.x.1,ordinalValue_mem.2 t.x.2,c t.value,ZFSet.mem_range.2 ⟨_,rfl⟩,rfl⟩
  · intro a ha
    obtain ⟨a,haLt,rfl⟩ := mem_ordinalValue_iff.1 ha
    exact mem_subsetCode.2 ⟨Sum.inl a,haLt,rfl⟩
  · intro b _ hh a ha x hx
    obtain ⟨b,rfl⟩ := ZFSet.mem_range.1 (below hh)
    obtain ⟨a,haLt,rfl⟩ := mem_ordinalValue_iff.1 ha
    obtain ⟨x,hxLt,rfl⟩ := mem_ordinalValue_iff.1 hx
    have bh := height_le.mp hh
    let y := p.rows ⟨a,haLt.le.trans bh⟩ ⟨b,bh⟩ haLt ⟨x,hxLt⟩
    refine ⟨c y,ZFSet.mem_range.2 ⟨_,rfl⟩,(r ⟨a,haLt.le.trans bh⟩ ⟨b,bh⟩ haLt ⟨x,hxLt⟩ y).2 rfl,?_⟩
    intro z hz hz'
    obtain ⟨z,rfl⟩ := ZFSet.mem_range.1 hz
    exact congrArg c ((r ⟨a,haLt.le.trans bh⟩ ⟨b,bh⟩ haLt ⟨x,hxLt⟩ z).1 hz').symm

theorem condition_code (p : Approx K A) :
    Condition (p.code (entryCoding c)) (dom K) (ZFSet.range c) (groupSub c) :=
  condition_code_at c p _ ((range_eq_subsetCode _) ▸ carrier_isOrdinal).isTransitive (ZFSet.mem_range.2 ⟨_,rfl⟩)

/-- The material condition formula defines precisely the codes of the two-coherent conditions. -/
theorem condition_iff (s : ZFSet.{u}) :
    Condition s (dom K) (ZFSet.range c) (groupSub c) ↔ ∃ p : Approx K A, p.code (entryCoding c) = s := by
  refine ⟨?_,fun ⟨p,eq⟩ => eq ▸ condition_code c p⟩
  rintro ⟨h,hh,⟨⟨shape,marks⟩,total⟩,coh⟩
  obtain ⟨η,rfl⟩ := ZFSet.mem_range.1 hh
  have val (a b : Iic η) (hab : a.1 < b.1) (x : Iio a.1) : ∃ y : A,
      tag (idx a.1) (idx b.1) (idx x.1) (c y) ∈ s ∧ ∀ z : A,
      tag (idx a.1) (idx b.1) (idx x.1) (c z) ∈ s → y = z := by
    obtain ⟨v,hv,he,uniq⟩ := total (idx b.1) (ZFSet.mem_range.2 ⟨_,rfl⟩) (height_le.2 b.2)
      (idx a.1) (ordinalValue_mem.2 hab) (idx x.1) (ordinalValue_mem.2 x.2)
    obtain ⟨y,rfl⟩ := ZFSet.mem_range.1 hv
    exact ⟨y,he,fun z hz => c.injective (uniq _ (ZFSet.mem_range.2 ⟨_,rfl⟩) hz).symm⟩
  let φ : Two (Iic η) A := fun a b hab x => (val a b hab x).choose
  have r : Reads c s φ := by
    intro a b hab x z
    exact ⟨(val a b hab x).choose_spec.2 _,fun h => h ▸ (val a b hab x).choose_spec.1⟩
  let p : Approx K A := ⟨η,φ,(coherent_iff c φ s r).1 coh⟩
  refine ⟨p,ZFSet.ext fun z => ?_⟩
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_subsetCode.1 hz
    cases i with
    | inl a => exact marks _ (ordinalValue_mem.2 hi)
    | inr t =>
      obtain ⟨hb,he⟩ := hi
      exact (r ⟨_,t.lt.le.trans hb⟩ ⟨_,hb⟩ t.lt t.x t.value).2 he
  · intro hz
    rcases shape z hz with ⟨a,ha,rfl⟩ | ⟨b,hb,hh,a,ha,x,hx,y,hy,rfl⟩
    · obtain ⟨a,h,rfl⟩ := mem_ordinalValue_iff.1 ha
      exact mem_subsetCode.2 ⟨Sum.inl a,h,rfl⟩
    · obtain ⟨b,rfl⟩ := ZFSet.mem_range.1 hb
      obtain ⟨a,haLt,rfl⟩ := mem_ordinalValue_iff.1 ha
      obtain ⟨x,hxLt,rfl⟩ := mem_ordinalValue_iff.1 hx
      obtain ⟨y,rfl⟩ := ZFSet.mem_range.1 hy
      have bh := height_le.1 hh
      let t : TwoEntry K A := ⟨a,b,haLt,⟨x,hxLt⟩,y⟩
      exact mem_subsetCode.2 ⟨Sum.inr t,⟨bh,(r ⟨a,haLt.le.trans bh⟩ ⟨b,bh⟩ haLt ⟨x,hxLt⟩ y).1 hz⟩,rfl⟩

end
end Threading.Material
