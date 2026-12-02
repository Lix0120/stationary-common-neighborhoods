import StationaryPH.Iteration.ChosenMaster

namespace Threading.Material
open Set Cardinal Extraction.InternalSets Forcing Forcing.SetFormula
universe u
noncomputable section
variable {ν κ : Cardinal.{u}} {M N : Set ZFSet.{u}} (E : Levy.Embedding ν κ M N)
private abbrev K (κ : Cardinal.{u}) := κ.ord.toType
variable {A : Type u} [AddCommGroup A] {r : Set (Approx (K κ) A)}
variable (c : A ↪ ZFSet.{u}) (high : ∀ a, ∃ p ∈ r, a ≤ p.height) (dir : DirectedOn (· ≥ ·) r) (up : IsUpperSet r)

def oldEntry (a b x : K κ) (z : A) := tag (ordinalValue a) (ordinalValue b) (ordinalValue x) (c z)
def lastEntry (a x : K κ) (z : A) := tag (ordinalValue a) (Levy.ordinalSet κ) (ordinalValue x) (c z)

omit [AddCommGroup A] in
private theorem old_ne_last (a b x l t : K κ) (z y : A) : oldEntry c a b x z ≠ lastEntry c l t y := by
  intro h
  have eq : ordinalValue b = Levy.ordinalSet κ := (ZFSet.pair_inj.1 (ZFSet.pair_inj.1 h).1).2
  have mem : ordinalValue b ∈ Levy.ordinalSet κ := ZFSet.mem_range.2 ⟨b,rfl⟩
  rw [eq] at mem; exact ZFSet.mem_irrefl _ mem

omit [AddCommGroup A] in
private theorem mark_ne_last (b a x : K κ) (z : A) : mark (ordinalValue b) ≠ lastEntry c a x z := by
  intro h
  have he := (ZFSet.pair_inj.1 h).1
  have mem : ({ordinalValue a} : ZFSet) ∈ ZFSet.pair (ordinalValue a) (Levy.ordinalSet κ) := ZFSet.mem_pair.2 (Or.inl rfl)
  rw [← he] at mem; exact ZFSet.not_mem_empty _ mem

theorem oldEntry_mem_part (p : Paired (K κ) A) (a b : K κ) (hab : a < b) (x : Iio a) (z : A) :
    oldEntry c a b x.1 z ∈ masterPart c p ↔
      ∃ hb : b ≤ p.condition.height, p.condition.rows ⟨a,hab.le.trans hb⟩ ⟨b,hb⟩ hab x = z := by
  have old := val_mem_subsetCode (entryCoding (K := K κ) c).injective (S := p.condition.entries) (a := Sum.inr ⟨a,b,hab,x,z⟩)
  rw [masterPart,ZFSet.mem_union]
  apply (or_iff_left _).trans old
  intro h; obtain ⟨l,t,he⟩ := (threadRows_mem_iff c p.rows _).1 h
  exact old_ne_last c a b x.1 l.1 t.1 z _ he.symm

theorem lastEntry_mem_part (p : Paired (K κ) A) (a : K κ) (x : Iio a) (z : A) :
    lastEntry c a x.1 z ∈ masterPart c p ↔ ∃ ha : a ≤ p.condition.height, -p.rows ⟨a,ha⟩ x = z := by
  rw [masterPart,ZFSet.mem_union]
  have no : lastEntry c a x.1 z ∉ p.condition.code (entryCoding c) := by
    intro h
    obtain ⟨i,_,he⟩ := mem_subsetCode.1 h
    rcases i with l | y
    · exact mark_ne_last c l a x.1 z he
    · exact old_ne_last c y.a y.b y.x.1 a x.1 y.value z he
  rw [or_iff_right no,threadRows_mem_iff]
  constructor
  · rintro ⟨l,t,h⟩
    obtain ⟨h₁,h₂⟩ := ZFSet.pair_inj.1 h
    obtain rfl : l.1 = a := ordinalValue_injective (ZFSet.pair_inj.1 h₁).1
    have hx : t = x := Subtype.ext (ordinalValue_injective (ZFSet.pair_inj.1 h₂).1)
    exact ⟨l.2,hx ▸ c.injective (ZFSet.pair_inj.1 h₂).2⟩
  · rintro ⟨h,rfl⟩; exact ⟨⟨a,h⟩,x,rfl⟩

variable [OrderBot (K κ)] [NoMaxOrder (K κ)]

theorem oldEntry_forced (s : AuxiliaryOrder E high) (a b : K κ) (hab : a < b) (x : Iio a) (z : A) :
    (check (oldEntry c a b x.1 z)).ForcesMem (masterName E c high dir up) s ↔
      genericTwo r high ⟨a,trivial⟩ ⟨b,trivial⟩ hab x = z := by
  rw [masterName_mem_iff]
  have val (u : AuxiliaryOrder E high) (h : b ≤ u.1.1.height) :
      (ofThread high dir up u.1.1).condition.rows ⟨a,hab.le.trans h⟩ ⟨b,h⟩ hab x =
        genericTwo r high ⟨a,trivial⟩ ⟨b,trivial⟩ hab x := rfl
  constructor
  · intro H; obtain ⟨u,_,hm⟩ := H s le_rfl
    obtain ⟨h,he⟩ := (oldEntry_mem_part c _ a b hab x z).1 hm
    exact (val u h).symm.trans he
  · intro he t _
    obtain ⟨v,hv,hb⟩ := Thread.unbounded_heights (genericTwo_coherent high dir) t.1.1 b
    let u : AuxiliaryOrder E high := ((v,t.1.2),t.2)
    exact ⟨u,⟨⟨hv,le_rfl⟩,le_rfl⟩,(oldEntry_mem_part c _ a b hab x z).2 ⟨hb,(val u hb).trans he⟩⟩

omit [NoMaxOrder (K κ)] in
theorem lastEntry_forced (s : AuxiliaryOrder E high) (a : K κ) (ha : a ≤ s.1.1.height) (x : Iio a) (z : A) :
    (check (lastEntry c a x.1 z)).ForcesMem (masterName E c high dir up) s ↔ -s.1.1.rows ⟨a,ha⟩ x = z := by
  rw [masterName_mem_iff]
  have val (u : AuxiliaryOrder E high) (hu : u ≤ s) :
      -u.1.1.rows ⟨a,ha.trans hu.1.1.height⟩ x = -s.1.1.rows ⟨a,ha⟩ x := congrArg Neg.neg (congrFun (hu.1.1.rows ⟨a,ha⟩) x)
  constructor
  · intro H; obtain ⟨u,hu,hm⟩ := H s le_rfl
    obtain ⟨_,he⟩ := (lastEntry_mem_part c _ a x z).1 hm
    exact (val u hu).symm.trans he
  · intro he t ht; exact ⟨t,le_rfl,(lastEntry_mem_part c _ a x z).2 ⟨ha.trans ht.1.1.height,(val t ht).trans he⟩⟩

/-- The old rows give the triangle equation outside a finite set. -/
theorem old_triangle (s : AuxiliaryOrder E high) (a b d : K κ) (hab : a < b) (hbd : b < d) :
    ∃ t ≤ s, ∃ bad : Finset (Iio a), ∀ u ≤ t, ∀ x : Iio a, x ∉ bad → ∀ y z k : A,
      (check (oldEntry c a b x.1 y)).ForcesMem (masterName E c high dir up) u →
      (check (oldEntry c b d x.1 z)).ForcesMem (masterName E c high dir up) u →
      (check (oldEntry c a d x.1 k)).ForcesMem (masterName E c high dir up) u → k - y = z := by
  classical
  let F := genericTwo r high
  let ab := F ⟨a,trivial⟩ ⟨b,trivial⟩ hab
  let bd := F ⟨b,trivial⟩ ⟨d,trivial⟩ hbd
  let ad := F ⟨a,trivial⟩ ⟨d,trivial⟩ (hab.trans hbd)
  have h : rowClass ad = rowClass (res hab.le bd + ab) := genericTwo_coherent high dir _ _ _ hab hbd
  let bad := (rowClass_eq_iff _ _).1 h
  refine ⟨s,le_rfl,bad.toFinset,?_⟩
  intro u _ x hx y z k hy hz hk
  have eq : ad x = (res hab.le bd + ab) x := not_not.mp (fun hn => hx (bad.mem_toFinset.2 hn))
  have hy' := (oldEntry_forced E c high dir up u a b hab x y).1 hy
  have hz' := (oldEntry_forced E c high dir up u b d hbd ⟨x.1,x.2.trans hab⟩ z).1 hz
  have hk' := (oldEntry_forced E c high dir up u a d (hab.trans hbd) x k).1 hk
  exact sub_eq_iff_eq_add.2 ((hk'.symm.trans eq).trans (congrArg₂ (· + ·) hz' hy'))

/-- At the last vertex the triangle equation comes from a bounded thread. -/
theorem last_triangle (s : AuxiliaryOrder E high) (a b : K κ) (hab : a < b) :
    ∃ t ≤ s, ∃ bad : Finset (Iio a), ∀ u ≤ t, ∀ x : Iio a, x ∉ bad → ∀ y z k : A,
      (check (oldEntry c a b x.1 y)).ForcesMem (masterName E c high dir up) u →
      (check (lastEntry c b x.1 z)).ForcesMem (masterName E c high dir up) u →
      (check (lastEntry c a x.1 k)).ForcesMem (masterName E c high dir up) u → k - y = z := by
  classical
  obtain ⟨τ,hτ,hb⟩ := Thread.unbounded_heights (genericTwo_coherent high dir) s.1.1 b
  let t : AuxiliaryOrder E high := ((τ,s.1.2),s.2)
  let A' : Iic τ.height := ⟨a,hab.le.trans hb⟩
  let B' : Iic τ.height := ⟨b,hb⟩
  let Φ := genericTwo r high ⟨a,trivial⟩ ⟨b,trivial⟩ hab
  have h : rowClass Φ = rowClass (res hab.le (τ.rows B') - τ.rows A') := τ.thread A' B' hab
  let bad := (rowClass_eq_iff _ _).1 h
  refine ⟨t,⟨⟨hτ,le_rfl⟩,le_rfl⟩,bad.toFinset,?_⟩
  intro u hu x hx y z k hy hz hk
  let xb : Iio b := ⟨x.1,x.2.trans hab⟩
  have eq : Φ x = τ.rows B' xb - τ.rows A' x := not_not.mp (fun hn => hx (bad.mem_toFinset.2 hn))
  have hy' := (oldEntry_forced E c high dir up u a b hab x y).1 hy
  have hb' : -τ.rows B' xb = z := (congrArg Neg.neg (congrFun (hu.1.1.rows B') xb)).symm.trans
    ((lastEntry_forced E c high dir up u b (hb.trans hu.1.1.height) xb z).1 hz)
  have ha' : -τ.rows A' x = k := (congrArg Neg.neg (congrFun (hu.1.1.rows A') x)).symm.trans
    ((lastEntry_forced E c high dir up u a (A'.2.trans hu.1.1.height) x k).1 hk)
  rw [← ha',← hb',hy'.symm.trans eq]; abel

theorem oldEntry_unique (s : AuxiliaryOrder E high) (a b : K κ) (hab : a < b) (x : Iio a) :
    ∃ t ≤ s, ∃ y : A, (check (oldEntry c a b x.1 y)).ForcesMem (masterName E c high dir up) t ∧
    ∀ u ≤ t, ∀ z : A, (check (oldEntry c a b x.1 z)).ForcesMem (masterName E c high dir up) u → z = y :=
  ⟨s,le_rfl,_,(oldEntry_forced E c high dir up s a b hab x _).2 rfl,
    fun u _ z hz => ((oldEntry_forced E c high dir up u a b hab x z).1 hz).symm⟩

theorem lastEntry_unique (s : AuxiliaryOrder E high) (a : K κ) (x : Iio a) :
    ∃ t ≤ s, ∃ y : A, (check (lastEntry c a x.1 y)).ForcesMem (masterName E c high dir up) t ∧
    ∀ u ≤ t, ∀ z : A, (check (lastEntry c a x.1 z)).ForcesMem (masterName E c high dir up) u → z = y := by
  obtain ⟨b,hb,ha⟩ := Thread.unbounded_heights (genericTwo_coherent high dir) s.1.1 a
  let t : AuxiliaryOrder E high := ((b,s.1.2),s.2)
  refine ⟨t,⟨⟨hb,le_rfl⟩,le_rfl⟩,_,(lastEntry_forced E c high dir up t a ha x _).2 rfl,?_⟩
  intro u hu z hz
  exact ((lastEntry_forced E c high dir up u a (ha.trans hu.1.1.height) x z).1 hz).symm.trans (congrArg Neg.neg (congrFun (hu.1.1.rows ⟨a,ha⟩) x))

end
end Threading.Material
