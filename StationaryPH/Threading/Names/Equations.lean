import StationaryPH.Threading.Names.Family
import StationaryPH.Threading.Names.Checked

namespace Threading
open Set Forcing Forcing.SetFormula Extraction.InternalSets FirstOrder
universe u
variable {K B : Type u} [LinearOrder K] [AddCommGroup B]
noncomputable section

abbrev EntryCode (K B : Type u) [LinearOrder K] := (OneEntry K B ⊕ TwoEntry K B) ↪ ZFSet.{u}
abbrev OneCoord (K : Type u) [LinearOrder K] := (a : K) × Iio a
abbrev RowPair (K : Type u) [LinearOrder K] := {i : K × K // i.1 < i.2}

namespace EntryCode
variable (v : EntryCode K B)

def one (z : OneEntry K B) := v (.inl z)
def two (z : TwoEntry K B) := v (.inr z)

def choices (i : OneCoord K) := ZFSet.range (fun b : B => v.one ⟨i.1,i.2,b⟩)
def coordinates := ZFSet.range v.choices

structure Violation (i : RowPair K) (s : Finset (Iio i.1.1)) (B : Type u) [AddCommGroup B] where
  x : Iio i.1.1
  outside : x ∉ s
  first : B
  second : B
  value : B
  ne : value ≠ second - first

def triple {i : RowPair K} {s : Finset (Iio i.1.1)} (z : Violation i s B) := ZFSet.range
  ![v.two ⟨i.1.1,i.1.2,i.2,z.x,z.value⟩,v.one ⟨i.1.1,z.x,z.first⟩,
    v.one ⟨i.1.2,⟨z.x.val,z.x.prop.trans i.2⟩,z.second⟩]

def exceptions (i : RowPair K) (s : Finset (Iio i.1.1)) := ZFSet.range (v.triple (i := i) (s := s))

def row (i : RowPair K) := ZFSet.range (v.exceptions i)
def rows := ZFSet.range v.row

omit [AddCommGroup B] in
theorem mem_one (ψ : One (univ : Set K) B) (z : OneEntry K B) :
    v.one z ∈ subsetCode v.one (oneGraph ψ) ↔ z ∈ oneGraph ψ := by
  rw [mem_subsetCode]
  exact ⟨fun ⟨t,ht,h⟩ => (Sum.inl.inj (v.injective h)) ▸ ht,fun h => ⟨_,h,rfl⟩⟩

omit [AddCommGroup B] in
theorem mem_two (Φ : Total K B) (z : TwoEntry K B) :
    v.two z ∈ subsetCode v.two (twoGraph Φ) ↔ z ∈ twoGraph Φ := by
  rw [mem_subsetCode]
  exact ⟨fun ⟨t,ht,h⟩ => (Sum.inr.inj (v.injective h)) ▸ ht,fun h => ⟨_,h,rfl⟩⟩

omit [AddCommGroup B] in
theorem one_not_two (Φ : Total K B) (z : OneEntry K B) :
    v.one z ∉ subsetCode v.two (twoGraph Φ) := by
  rw [mem_subsetCode]
  rintro ⟨_,_,h⟩
  cases v.injective h

omit [AddCommGroup B] in
theorem two_not_one (ψ : One (univ : Set K) B) (z : TwoEntry K B) :
    v.two z ∉ subsetCode v.one (oneGraph ψ) := by
  rw [mem_subsetCode]
  rintro ⟨_,_,h⟩
  cases v.injective h

end EntryCode

/-- Every row coordinate has a value in the proposed graph. -/
def totalRowsF (d g : α) : Fml α := allIn d fun i b => exIn b fun j z => isMem z (j (i g))

/-- The finite condition that an offending triple has all its entries in the two graphs. -/
def occupiedF (t g f : α) : Fml α := allIn t fun i z => (isMem z (i g)).not.imp (isMem z (i f))

/-- For each pair there is a finite set of exceptions outside which no offending
triple occurs. The checked parameter d lists the possible finite exception sets. -/
def trivialRowsF (d g f : α) : Fml α := allIn d fun i b => exIn b fun j s =>
  allIn s fun k t => (occupiedF t (k (j (i g))) (k (j (i f)))).not

theorem realize_totalRowsF {M : Set ZFSet.{u}} (hM : Transitive M) (ρ : α → M) (d g : α) :
    (totalRowsF d g).Realize ρ ↔ ∀ b ∈ (ρ d).1, ∃ z ∈ b, z ∈ (ρ g).1 := by
  simp only [totalRowsF,realize_allIn hM,realize_exIn hM,realize_isMem,extend,Sum.elim_inl,Sum.elim_inr,exists_prop]

theorem realize_occupiedF {M : Set ZFSet.{u}} (hM : Transitive M) (ρ : α → M) (t g f : α) :
    (occupiedF t g f).Realize ρ ↔ ∀ z ∈ (ρ t).1, z ∈ (ρ g).1 ∨ z ∈ (ρ f).1 := by
  classical
  simp only [occupiedF,realize_allIn hM,Language.Formula.realize_imp,Language.Formula.realize_not,realize_isMem,
    extend,Sum.elim_inl,Sum.elim_inr,not_imp_comm (a := False)]
  exact forall_congr' fun _ => forall_congr' fun _ => or_iff_not_imp_left.symm

theorem realize_trivialRowsF {M : Set ZFSet.{u}} (hM : Transitive M) (ρ : α → M) (d g f : α) :
    (trivialRowsF d g f).Realize ρ ↔ ∀ b ∈ (ρ d).1, ∃ s ∈ b, ∀ t ∈ s, ¬ ∀ z ∈ t, z ∈ (ρ g).1 ∨ z ∈ (ρ f).1 := by
  simp only [trivialRowsF,realize_allIn hM,realize_exIn hM,Language.Formula.realize_not,realize_occupiedF hM,
    extend,Sum.elim_inl,Sum.elim_inr,exists_prop]

end
end Threading
