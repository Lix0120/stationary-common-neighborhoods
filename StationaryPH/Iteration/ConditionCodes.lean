import StationaryPH.Threading.Names.Family
import StationaryPH.Iteration.Cone

namespace Threading
open Set Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {K A : Type u} [LinearOrder K] [AddCommGroup A]

/-- A condition of R as a set ordered by reverse inclusion. -/
def Approx.entries (p : Approx K A) : Set (K ⊕ TwoEntry K A) :=
  {i | match i with
    | .inl a => a < p.height
    | .inr t => ∃ hb : t.b ≤ p.height, p.rows ⟨t.a,t.lt.le.trans hb⟩ ⟨t.b,hb⟩ t.lt t.x = t.value}

theorem Approx.entries_subset {p q : Approx K A} : q.entries ⊆ p.entries ↔ p ≤ q := by
  constructor
  · intro sub
    have h : q.height ≤ p.height := le_of_not_gt fun hn => (lt_irrefl p.height) (sub (a := .inl p.height) hn)
    refine ⟨h,fun a b hab => funext fun x => ?_⟩
    let t : TwoEntry K A := ⟨a.1,b.1,hab,x,q.rows a b hab x⟩
    have he := sub (a := .inr t) (show Sum.inr t ∈ q.entries from ⟨b.2,rfl⟩)
    exact he.choose_spec
  · intro h i hi
    cases i with
    | inl a => exact lt_of_lt_of_le hi h.height
    | inr t =>
      obtain ⟨hb,he⟩ := hi
      exact ⟨hb.trans h.height,(congrFun (h.rows ⟨t.a,t.lt.le.trans hb⟩ ⟨t.b,hb⟩ t.lt) t.x).trans he⟩

variable (v : K ⊕ TwoEntry K A ↪ ZFSet.{u})

def Approx.code (p : Approx K A) := subsetCode v p.entries

theorem Approx.code_subset {p q : Approx K A} : q.code v ⊆ p.code v ↔ p ≤ q := by
  rw [← entries_subset]
  exact ⟨fun h i hi => (val_mem_subsetCode v.injective).mp (h ((val_mem_subsetCode v.injective).mpr hi)),
    fun h _ hz => by obtain ⟨i,hi,rfl⟩ := mem_subsetCode.mp hz; exact mem_subsetCode.mpr ⟨i,h hi,rfl⟩⟩

theorem Approx.code_injective : Function.Injective (Approx.code v) := fun _ _ eq =>
  le_antisymm ((code_subset v).1 (eq.symm ▸ fun _ h => h)) ((code_subset v).1 (eq ▸ fun _ h => h))

theorem Approx.code_top [OrderBot K] : (⊤ : Approx K A).code v = ∅ := by
  have he : (⊤ : Approx K A).entries = ∅ := by
    apply eq_empty_iff_forall_not_mem.2
    rintro (a | t) h
    · exact (not_lt_of_ge bot_le) h
    · exact (not_lt_of_ge (h.choose.trans bot_le)) t.lt
  rw [Approx.code,he,subsetCode_empty]

def Approx.poset [OrderBot K] : Levy.Poset.{u} :=
  ⟨ZFSet.range (Approx.code v),ZFSet.mem_range.mpr ⟨⊤,Approx.code_top v⟩⟩

/-- R is isomorphic to the material poset of condition codes. -/
def Approx.posetIso [OrderBot K] : Approx K A ≃o (Approx.poset v).Condition where
  toFun p := (poset v).ofMem (p.code v) (ZFSet.mem_range.mpr ⟨p,rfl⟩)
  invFun q := (ZFSet.mem_range.mp ((poset v).code_mem q)).choose
  left_inv p := (code_injective v) ((ZFSet.mem_range.mp ((poset v).code_mem _)).choose_spec.trans ((poset v).code_ofMem _ _))
  right_inv q := (poset v).code_injective (((poset v).code_ofMem _ _).trans (ZFSet.mem_range.mp ((poset v).code_mem q)).choose_spec)
  map_rel_iff' := by
    intro p q
    change (poset v).code ((poset v).ofMem _ _) ⊆ (poset v).code ((poset v).ofMem _ _) ↔ _
    simp only [Levy.Poset.code_ofMem,Approx.code_subset]

theorem Approx.orderCode_eq [OrderBot K] : orderCode (Approx.code v) = orderCode (poset v).code := by
    apply ZFSet.ext; intro z
    rw [orderCode,mem_subsetCode,(poset v).mem_orderCode]
    change (∃ p : Approx K A × Approx K A, p.1 ≤ p.2 ∧ ZFSet.pair _ _ = z) ↔ _
    constructor
    · rintro ⟨⟨p,q⟩,h,rfl⟩
      exact ⟨_,ZFSet.mem_range.mpr ⟨p,rfl⟩,_,ZFSet.mem_range.mpr ⟨q,rfl⟩,rfl,(code_subset v).2 h⟩
    · rintro ⟨_,ha,_,hb,rfl,h⟩
      obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp ha
      obtain ⟨q,rfl⟩ := ZFSet.mem_range.mp hb
      exact ⟨(p,q),(code_subset v).1 h,rfl⟩

theorem Approx.posetIn [OrderBot K] {M : Set ZFSet.{u}} (W : ZFCMinus M) (hr : ZFSet.range (Approx.code v) ∈ M) :
    PosetIn M (Approx.code v) := by
  have m := (poset v).posetIn W hr
  have h := orderCode_eq v
  exact ⟨fun p => W.transitive hr (ZFSet.mem_range.mpr ⟨p,rfl⟩),hr,h ▸ m.order⟩

end
end Threading
