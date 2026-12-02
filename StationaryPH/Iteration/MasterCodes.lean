import StationaryPH.Iteration.ConditionCodes
import StationaryPH.Threading.Master

namespace Threading
open Set Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {K J A : Type u} [LinearOrder K] [LinearOrder J] [AddCommGroup A] {δ : J}
variable (e : K ≃o Iio δ) (v : J ⊕ TwoEntry J A ↪ ZFSet.{u})

private def ord (i : K) : J := (e i).1

private theorem strictOrd : StrictMono (ord e) := fun _ _ h => e.strictMono h

private theorem old_of_lt {a : J} (ha : a < δ) : ∃ k, ord e k = a :=
  ⟨e.symm ⟨a,ha⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩

private def oldTag : K ⊕ TwoEntry K A → J ⊕ TwoEntry J A
  | .inl a => .inl (ord e a)
  | .inr t => .inr ⟨ord e t.a,ord e t.b,strictOrd e t.lt,⟨ord e t.x.1,strictOrd e t.x.2⟩,t.value⟩

def oldCode (p : Approx K A) : ZFSet.{u} := subsetCode (v ∘ oldTag e) p.entries

private def lastTag (a : K) (x : Iio a) (z : A) : J ⊕ TwoEntry J A :=
  .inr ⟨ord e a,δ,(e a).2,⟨ord e x.1,strictOrd e x.2⟩,-z⟩

/-- The new entries contributed by a threading condition. -/
def lastCode {Φ : Total K A} (t : Thread Φ) : ZFSet.{u} :=
  ZFSet.range fun i : (a : Iic t.height) × Iio a.1 => v (lastTag e i.1.1 i.2 (t.rows i.1 i.2))

private theorem mem_oldCode (p : Approx K A) (z : ZFSet.{u}) :
    z ∈ oldCode e v p ↔ ∃ i ∈ p.entries, v (oldTag e i) = z := mem_subsetCode

private theorem mem_lastCode {Φ : Total K A} (t : Thread Φ) (z : ZFSet.{u}) :
    z ∈ lastCode e v t ↔ ∃ (a : Iic t.height) (x : Iio a.1), v (lastTag e a.1 x (t.rows a x)) = z := by
  rw [lastCode,ZFSet.mem_range]; exact ⟨fun ⟨⟨a,x⟩,h⟩ => ⟨a,x,h⟩,fun ⟨a,x,h⟩ => ⟨⟨a,x⟩,h⟩⟩

private theorem mem_sUnion_subsetCode {I : Type u} (f : I → ZFSet.{u}) (S : Set I) (z : ZFSet.{u}) :
    z ∈ (subsetCode f S).sUnion ↔ ∃ i ∈ S, z ∈ f i := by
  rw [ZFSet.mem_sUnion]
  exact ⟨fun ⟨y,hy,hz⟩ => by obtain ⟨i,hi,rfl⟩ := mem_subsetCode.1 hy; exact ⟨i,hi,hz⟩,
    fun ⟨i,hi,h⟩ => ⟨_,mem_subsetCode.2 ⟨i,hi,rfl⟩,h⟩⟩

/-- In the second lift, the code of m is the union of the old entries and the rows
with last vertex δ. In particular the master condition is in the target model. -/
theorem material_master [NoMaxOrder K] {G : Set (Approx K A)} (high : ∀ a, ∃ p ∈ G, a ≤ p.height)
    (dir : DirectedOn (· ≥ ·) G) {H : Set (Thread (genericTwo G high))}
    (ht : ∀ a, ∃ t ∈ H, a ≤ t.height) (hd : DirectedOn (· ≥ ·) H) :
    ∃ (m : Approx J A), m.height = δ ∧
      m.code v = (subsetCode (oldCode e v) G).sUnion ∪ (subsetCode (lastCode e v) H).sUnion ∧
      ∀ p ∈ G, oldCode e v p ⊆ m.code v := by
  obtain ⟨m,hm,ψ,restrictψ,last,below⟩ := master_condition e high dir ht hd
  have leH (a : K) : ord e a ≤ m.height := (e a).2.le.trans_eq hm.symm
  have readOld (p : Approx K A) (hp : p ∈ G) (a b : Iic p.height) (hab : a.1 < b.1) (x : Iio a.1) :
      m.rows ⟨ord e a.1,leH _⟩ ⟨ord e b.1,leH _⟩ (strictOrd e hab) ⟨ord e x.1,strictOrd e x.2⟩ = p.rows a b hab x := by
    obtain ⟨q,hq,he,rows⟩ := below p hp
    have h₁ : ord e a.1 ≤ q.height := ((strictOrd e).monotone a.2).trans_eq he.symm
    have h₂ : ord e b.1 ≤ q.height := ((strictOrd e).monotone b.2).trans_eq he.symm
    exact (congrFun (hq.rows ⟨ord e a.1,h₁⟩ ⟨ord e b.1,h₂⟩ (strictOrd e hab)) _).trans (rows a b hab x)
  have readLast (t : Thread (genericTwo G high)) (ht' : t ∈ H) (a : Iic t.height) (x : Iio a.1) :
      m.rows ⟨ord e a.1,leH _⟩ ⟨δ,hm.ge⟩ (e a.1).2 ⟨ord e x.1,strictOrd e x.2⟩ = -t.rows a x := by
    exact (last a.1 x).trans (congrArg Neg.neg (congrArg (fun y : One (Iic t.height) A => y a x) (restrictψ t ht')))
  have old (p : Approx K A) (hp : p ∈ G) : oldCode e v p ⊆ m.code v := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := (mem_oldCode e v _ _).1 hz
    apply (val_mem_subsetCode v.injective).2
    cases i with
    | inl a => exact (e a).2.trans_eq hm.symm
    | inr t =>
      obtain ⟨hb,he⟩ := hi
      exact ⟨leH _,(readOld p hp ⟨t.a,t.lt.le.trans hb⟩ ⟨t.b,hb⟩ t.lt t.x).trans he⟩
  refine ⟨m,hm,?_,old⟩
  apply ZFSet.ext; intro z
  rw [ZFSet.mem_union,mem_sUnion_subsetCode,mem_sUnion_subsetCode]
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_subsetCode.1 h
    cases i with
    | inl a =>
      obtain ⟨a,rfl⟩ := old_of_lt e (show a < δ from hm ▸ hi)
      obtain ⟨b,hab⟩ := exists_gt a
      obtain ⟨p,hp,hb⟩ := high b
      exact Or.inl ⟨p,hp,(mem_oldCode e v _ _).2 ⟨.inl a,hab.trans_le hb,rfl⟩⟩
    | inr t =>
      obtain ⟨a,b,hab,⟨x,hxa⟩,value⟩ := t
      obtain ⟨hb,he⟩ := hi
      have hδ : b ≤ δ := hb.trans_eq hm
      obtain ⟨a,rfl⟩ := old_of_lt e (hab.trans_le hδ)
      obtain ⟨x,rfl⟩ := old_of_lt e (hxa.trans (e a).2)
      have hx : x < a := (strictOrd e).lt_iff_lt.mp hxa
      rcases hδ.lt_or_eq with h | rfl
      · obtain ⟨b,rfl⟩ := old_of_lt e h
        obtain ⟨p,hp,hb⟩ := high b
        have ha : a < b := (strictOrd e).lt_iff_lt.mp hab
        let i : TwoEntry K A := ⟨a,b,ha,⟨x,hx⟩,value⟩
        have hI : Sum.inr i ∈ p.entries := ⟨hb,(readOld p hp ⟨a,ha.le.trans hb⟩ ⟨b,hb⟩ ha ⟨x,hx⟩).symm.trans he⟩
        exact Or.inl ⟨p,hp,(mem_oldCode e v _ _).2 ⟨.inr i,hI,rfl⟩⟩
      · obtain ⟨t,ht',h⟩ := ht a
        have eq := (readLast t ht' ⟨a,h⟩ ⟨x,hx⟩).symm.trans he
        change -t.rows ⟨a,h⟩ ⟨x,hx⟩ = value at eq
        exact Or.inr ⟨t,ht',(mem_lastCode e v _ _).2 ⟨⟨a,h⟩,⟨x,hx⟩,by unfold lastTag; rw [eq]⟩⟩
  · rintro (⟨p,hp,h⟩ | ⟨t,ht',h⟩)
    · exact old p hp h
    · obtain ⟨a,x,rfl⟩ := (mem_lastCode e v _ _).1 h
      exact (val_mem_subsetCode v.injective).2 ⟨hm.ge,readLast t ht' a x⟩

theorem material_master_mem [NoMaxOrder K] {G : Set (Approx K A)} (high : ∀ a, ∃ p ∈ G, a ≤ p.height)
    (dir : DirectedOn (· ≥ ·) G) {H : Set (Thread (genericTwo G high))}
    (ht : ∀ a, ∃ t ∈ H, a ≤ t.height) (hd : DirectedOn (· ≥ ·) H) {N : Set ZFSet.{u}}
    (W : ZFCMinus N) (hr : subsetCode (oldCode e v) G ∈ N) (hT : subsetCode (lastCode e v) H ∈ N) :
    ∃ (m : Approx J A), m.height = δ ∧ m.code v ∈ N ∧ ∀ p ∈ G, oldCode e v p ⊆ m.code v := by
  obtain ⟨m,hm,eq,lower⟩ := material_master e v high dir ht hd
  exact ⟨m,hm,eq ▸ union_mem_model W.separationReplacement (W.union_mem hr) (W.union_mem hT),lower⟩

end
end Threading
