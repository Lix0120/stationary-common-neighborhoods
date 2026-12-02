import StationaryPH.Iteration.GroupSumCarrier

namespace Threading.GroupIn
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets Levy
universe u
noncomputable section
open scoped Classical
variable {V : Set ZFSet.{u}} {I : Type u} {A : I → Type u} [∀ i, AddCommGroup (A i)]
variable (idx : I ↪ ZFSet.{u}) (v : ∀ i, A i ↪ ZFSet.{u})

def familyKey (a : Σ i, A i × A i) := ZFSet.pair (idx a.1) (ZFSet.pair (v a.1 a.2.1) (v a.1 a.2.2))

def familySub := graph (familyKey idx v) (fun a => v a.1 (a.2.1 - a.2.2))

omit [∀ i, AddCommGroup (A i)] in
theorem familyKey_injective : Function.Injective (familyKey idx v) := by
  rintro ⟨i,x,y⟩ ⟨k,r,s⟩ h
  obtain ⟨ik,he⟩ := ZFSet.pair_inj.1 h
  obtain rfl := idx.injective ik
  obtain ⟨h₁,h₂⟩ := ZFSet.pair_inj.1 he
  obtain rfl := (v i).injective h₁
  obtain rfl := (v i).injective h₂
  rfl

theorem vector_value (zv : ∀ i, v i 0 = ∅) (f : Π₀ i, A i) (i : I) :
    valueAt (vectorCode idx v f) (idx i) = v i (f i) := by
  by_cases h : f i = 0
  · have he : sectionAt (vectorCode idx v f) (idx i) = ∅ := (ZFSet.eq_empty _).2 fun x hx =>
      ((vector_edge idx v f i x).1 (mem_sectionAt.1 hx)).1 h
    rw [valueAt,he,ZFSet.sUnion_empty,h,zv]
  · have he : sectionAt (vectorCode idx v f) (idx i) = {v i (f i)} := by
      ext x; rw [mem_sectionAt,vector_edge,ZFSet.mem_singleton]
      exact ⟨fun m => m.2.symm,fun m => ⟨h,m.symm⟩⟩
    rw [valueAt,he,ZFSet.sUnion_singleton]

theorem subsetCode_forall_eq {K J : Type u} {k : K → ZFSet.{u}} {i : J → ZFSet.{u}}
    (W : ZFCMinus V) (hk : Function.Injective k) (hi : Function.Injective i) (K₀ : ZFSet.range k ∈ V) (J₀ : ZFSet.range i ∈ V)
    {f g : K × J → ZFSet.{u}} (tf : Term V (prodCode k i) f) (tg : Term V (prodCode k i) g) :
    subsetCode k {a | ∀ j, f (a,j) = g (a,j)} ∈ V := by
  let w := prodCode k i
  have full : ZFSet.range w ∈ V := (range_prodCode _ _).symm ▸ W.prod_mem K₀ J₀
  let G := {x | f x = g x}
  have ok := W.separationReplacement.sep_eq full tf tg
  let B := (univ : Set (K × J)) \ G
  have bad : subsetCode w B ∈ V := by rw [subsetCode_diff (prodCode_injective hk hi),←range_eq_subsetCode]; exact W.diff_mem full ok
  let a (b : B) := w b.1
  let F := ZFSet.range (fun b : B => k b.1.1)
  have fail : F ∈ V := by
    have h := W.termImage_mem (v := a) bad (Term.first .input)
    simpa only [F,a,w,prodCode,firstCoord_pair] using h
  have eq : subsetCode k {x | ∀ j, f (x,j) = g (x,j)} = ZFSet.range k \ F := by
    apply ZFSet.ext; intro x
    rw [mem_subsetCode,ZFSet.mem_diff,ZFSet.mem_range]
    constructor
    · rintro ⟨b,hb,rfl⟩; refine ⟨⟨b,rfl⟩,?_⟩
      rintro h; obtain ⟨z,he⟩ := ZFSet.mem_range.1 h
      apply z.2.2
      change f (z.1.1,z.1.2) = g (z.1.1,z.1.2)
      rw [hk he]
      exact hb _
    · rintro ⟨⟨b,rfl⟩,no⟩; refine ⟨b,?_,rfl⟩
      intro j; by_contra! h
      exact no (ZFSet.mem_range.2 ⟨⟨(b,j),trivial,h⟩,rfl⟩)
  exact eq.symm ▸ W.diff_mem K₀ fail

/-- A family of coded subtraction tables gives a material presentation of its direct sum. -/
theorem directSum (W : ZFCMinus V) (pw : HasPowerSet V) (zv : ∀ i, v i 0 = ∅)
    (indices : ZFSet.range idx ∈ V) (cell : cells idx v ∈ V) (tab : familySub idx v ∈ V) :
    Nonempty (GroupIn V (Π₀ i, A i)) := by
  let w := vectorCode idx v
  let K := Π₀ i, A i
  let c : (K × K) × K → ZFSet.{u} := prodCode (prodCode w w) w
  have zi : zeros idx v ∈ V := by
    have h := W.termImage_mem indices ((Term.input (W := V) (v := idx)).pair (.param W.empty_mem))
    simpa only [zeros,zv] using h
  have ran := vector_carrier_mem idx v W pw cell zi
  have ranC : ZFSet.range c ∈ V := by rw [show c = _ from rfl,range_prodCode,range_prodCode]; exact W.prod_mem (W.prod_mem ran ran) ran
  let x := Term.input (W := V) (v := prodCode c idx)
  let i := x.second
  let at₁ := Term.app x.first.first.first i
  let at₂ := Term.app x.first.first.second i
  let at₃ := Term.app x.first.second i
  let sub := Term.app (.param tab) (Term.pair i (at₁.pair at₂))
  have ci := prodCode_injective (prodCode_injective (vectorCode_injective idx v) (vectorCode_injective idx v)) (vectorCode_injective idx v)
  have ok := subsetCode_forall_eq W ci idx.injective ranC indices at₃ sub
  have ev (a b : K) (k : I) :
      valueAt (familySub idx v) (ZFSet.pair (idx k) (ZFSet.pair (v k (a k)) (v k (b k)))) = v k (a k - b k) :=
    valueAt_graph (familyKey_injective idx v) ⟨k,a k,b k⟩
  simp only [w,c,prodCode,firstCoord_pair,secondCoord_pair,vector_value idx v zv,ev,(v _).injective.eq_iff] at ok
  refine ⟨⟨⟨w,vectorCode_injective idx v⟩,ran,?_⟩⟩
  have eq : graph (prodCode w w) (fun t : K × K => w (t.1 - t.2)) =
      subsetCode c {t | ∀ i, t.2 i = t.1.1 i - t.1.2 i} := by
    apply ZFSet.ext; intro x
    rw [mem_subsetCode,graph,ZFSet.mem_range]; constructor
    · rintro ⟨⟨a,b⟩,rfl⟩; exact ⟨((a,b),a-b),fun _ => rfl,rfl⟩
    · rintro ⟨⟨⟨a,b⟩,d⟩,e,rfl⟩; obtain rfl : d = a-b := DFinsupp.ext e
      exact ⟨(a,b),rfl⟩
  exact eq.symm ▸ ok

end
end Threading.GroupIn
