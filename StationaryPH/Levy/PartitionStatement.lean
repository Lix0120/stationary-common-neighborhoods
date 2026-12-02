import StationaryPH.Levy.StationaryFormula

namespace Levy
open Set Cardinal FirstOrder Extraction Extraction.InternalSets Forcing Forcing.SetFormula
universe u
noncomputable section
variable {α : Type} {M : Set ZFSet.{u}} {κ Λ : Cardinal.{u}}

private def twoCommon (k r i b x z : α) : Fml α := exSets fun j a =>
  isUnorderedPair a (j x) (j z) ⊓ commonWhere (j k) (j r) (j i) (j b) a

private theorem realize_twoCommon (m : ZFCMinus M) (ρ : α → M) (k r i b x z : α)
    (hk : (ρ k).1 = ordinalSet κ) (c : PairColoring κ.ord.toType Λ.ord.toType)
    (hr : (ρ r).1 = Coding.coloringGraphWith (vertex κ) (vertex Λ) c)
    (t : Λ.ord.toType) (hi : (ρ i).1 = vertex Λ t) (B : Set κ.ord.toType)
    (hb : (ρ b).1 = subsetCode (vertex κ) B) (a y : κ.ord.toType)
    (hx : (ρ x).1 = vertex κ a) (hz : (ρ z).1 = vertex κ y) :
    (twoCommon k r i b x z).Realize ρ ↔ StationaryOver M (gamma c t B {a,y}) := by
  classical
  have eq : subsetCode (vertex κ) (↑({a,y} : Finset _) : Set _) = ({(ρ x).1,(ρ z).1} : ZFSet) := by
    rw [hx,hz]; exact Coding.finCode_pair (v := vertex κ) a y
  rw [twoCommon,realize_exSets]
  simp only [Language.Formula.realize_inf,realize_isUnorderedPair m.transitive,extend,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨s,hs,h⟩
    exact (realize_commonWhere m (extend ρ s) (.inl k) (.inl r) (.inl i) (.inl b) (.inr ()) hk c hr t hi B _ hb (hs.trans eq.symm)).1 h
  · intro h
    let s : M := ⟨_,m.pair_mem (ρ x).2 (ρ z).2⟩
    exact ⟨s,rfl,(realize_commonWhere m (extend ρ s) (.inl k) (.inl r) (.inl i) (.inl b) (.inr ()) hk c hr t hi B _ hb eq.symm).2 h⟩

def patternWhere (k r i b s : α) : Fml α := stationaryWhere k
  (isMem (Sum.inr ()) (Sum.inl b) ⊓ allIn (Sum.inl s) fun j x =>
    twoCommon (j (Sum.inl k)) (j (Sum.inl r)) (j (Sum.inl i)) (j (Sum.inl b)) x (j (Sum.inr ())))

theorem realize_patternWhere (m : ZFCMinus M) (ρ : α → M) (k r i b s : α)
    (hk : (ρ k).1 = ordinalSet κ) (c : PairColoring κ.ord.toType Λ.ord.toType)
    (hr : (ρ r).1 = Coding.coloringGraphWith (vertex κ) (vertex Λ) c)
    (t : Λ.ord.toType) (hi : (ρ i).1 = vertex Λ t) (B S : Set κ.ord.toType)
    (hb : (ρ b).1 = subsetCode (vertex κ) B) (hS : (ρ s).1 = subsetCode (vertex κ) S) :
    (patternWhere k r i b s).Realize ρ ↔ StationaryOver M {z ∈ B | ∀ x ∈ S, StationaryOver M (gamma c t B {x,z})} := by
  apply realize_stationaryWhere m.transitive _ _ _ hk
  intro y hy
  let env := extend ρ (⟨_,hy⟩ : M)
  rw [Language.Formula.realize_inf,realize_isMem,realize_allIn m.transitive]
  change (vertex κ y ∈ (ρ b).1 ∧ ∀ z (hz : z ∈ (ρ s).1), _) ↔ _
  rw [hb,val_mem_subsetCode ordinalValue_injective]
  apply and_congr_right; intro _
  constructor
  · intro h x hx
    have hz : vertex κ x ∈ (ρ s).1 := hS.symm ▸ mem_subsetCode.2 ⟨x,hx,rfl⟩
    let ξ : M := ⟨_,m.transitive (ρ s).2 hz⟩
    exact (realize_twoCommon m (extend env ξ) (.inl (.inl k)) (.inl (.inl r)) (.inl (.inl i)) (.inl (.inl b)) (.inr ()) (.inl (.inr ())) hk c hr t hi B hb x y rfl rfl).1 (h _ hz)
  · intro h z hz
    obtain ⟨x,hx,rfl⟩ := mem_subsetCode.1 (hS ▸ hz)
    let ξ : M := ⟨_,m.transitive (ρ s).2 hz⟩
    exact (realize_twoCommon m (extend env ξ) (.inl (.inl k)) (.inl (.inl r)) (.inl (.inl i)) (.inl (.inl b)) (.inr ()) (.inl (.inr ())) hk c hr t hi B hb x y rfl rfl).2 (h x hx)

/-- The two stationarity assertions (1.1) and (1.3) of Theorems 1.1 and 1.2. -/
inductive Neighborhood where
  | common
  | pattern

namespace Neighborhood

def formula (p : Neighborhood) (k r i b s : α) : Fml α :=
  match p with
  | .common => commonWhere k r i b s
  | .pattern => patternWhere k r i b s

def holds (p : Neighborhood) (M : Set ZFSet.{u}) (c : PairColoring κ.ord.toType Λ.ord.toType)
    (t : Λ.ord.toType) (B S : Set κ.ord.toType) : Prop :=
  match p with
  | .common => StationaryOver M {y ∈ B | ∀ x ∈ S, y ∈ neighbors c t x}
  | .pattern => StationaryOver M {z ∈ B | ∀ x ∈ S, StationaryOver M (gamma c t B {x,z})}

theorem realize_formula (p : Neighborhood) (m : ZFCMinus M) (ρ : α → M) (k r i b s : α)
    (hk : (ρ k).1 = ordinalSet κ) (c : PairColoring κ.ord.toType Λ.ord.toType)
    (hr : (ρ r).1 = Coding.coloringGraphWith (vertex κ) (vertex Λ) c)
    (t : Λ.ord.toType) (hi : (ρ i).1 = vertex Λ t) (B S : Set κ.ord.toType)
    (hb : (ρ b).1 = subsetCode (vertex κ) B) (hS : (ρ s).1 = subsetCode (vertex κ) S) :
    (p.formula k r i b s).Realize ρ ↔ p.holds M c t B S := by
  cases p
  · exact realize_commonWhere m ρ k r i b s hk c hr t hi B S hb hS
  · exact realize_patternWhere m ρ k r i b s hk c hr t hi B S hb hS

def witness (p : Neighborhood) (k d r i b : α) : Fml α :=
  isSubset b k ⊓ allSets fun j s => (isSubset s (j b) ⊓ sizeLTF s (j d)).imp
    (p.formula (j k) (j r) (j i) (j b) s)

/-- Every coloring of [k]² into l has witnesses for the indicated stationarity assertion
for all subsets of the witness set of size less than d. -/
def principle (p : Neighborhood) (k l d : α) : Fml α := allSets fun j r =>
  (pairColoringF r (j k) (j l)).imp (exIn (j l) fun h i => exSets fun n b =>
    p.witness (n (h (j k))) (n (h (j d))) (n (h r)) (n i) b)

end Neighborhood
end
end Levy
