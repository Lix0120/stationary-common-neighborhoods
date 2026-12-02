import StationaryPH.Forcing.FormulaCalculus
import StationaryPH.Forcing.HereditaryFormula
import StationaryPH.Forcing.SmallRepresentative

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {P : Type u} [Preorder P] {α : Type}

private abbrev AllNames (P : Type u) := (Set.univ : Set (Name P))
private abbrev asName (a : Name P) : AllNames P := ⟨a,trivial⟩

private def ForcedValue (g i y : Name P) (p : P) : Prop :=
  ∀ z : AllNames P, ∀ q ≤ p, Name.ForcesMem z.1 y q ↔
    Holds (AllNames P) (memEval (0 : Fin 3) 1 2) ![z,asName g,asName i] q

private theorem holds_isValue (ρ : α → AllNames P) (y g i : α) (p : P) :
    Holds (AllNames P) (isValue y g i) ρ p ↔ ForcedValue (ρ g).1 (ρ i).1 (ρ y).1 p := by
  rw [isValue,holds_allSets]
  apply forall_congr'; intro z
  change Holds _ (_ ⊓ _) _ p ↔ _
  rw [holds_inf]
  let env := addArg ρ z
  let f : Fin 3 → α ⊕ Unit := ![.inr (),.inl g,.inl i]
  let φ := memEval (0 : Fin 3) 1 2
  have rel (q : P) : Holds (AllNames P) (φ.relabel f) env q ↔ Holds (AllNames P) φ ![z,ρ g,ρ i] q := by
    rw [holds_relabel]
    have h : env ∘ f = ![z,ρ g,ρ i] := by funext j; fin_cases j <;> rfl
    rw [h]
  constructor
  · intro h q hq
    exact ⟨fun hm => (rel q).1 (h.1 q hq hm),fun H => h.2 q hq ((rel q).2 H)⟩
  · intro H
    exact ⟨fun q hq h => (rel q).2 ((H q hq).1 h),fun q hq h => (H q hq).2 ((rel q).1 h)⟩

private theorem ForcedValue.unique {g i x y : Name P} {p : P} (h : ForcedValue g i x p) (h' : ForcedValue g i y p) :
    Name.ForcesEq x y p := Name.forcesEq_of_mem_iff (fun z q hq => (h (asName z) q hq).trans (h' (asName z) q hq).symm)

private theorem ForcedValue.congr_index {g i j x : Name P} {p q : P} (h : ForcedValue g i x p)
    (hq : q ≤ p) (he : Name.ForcesEq i j q) : ForcedValue g j x q := by
  intro z r hr
  apply (h z r (hr.trans hq)).trans
  apply forces_congr (memEval (0 : Fin 3) 1 2)
  · intro k; fin_cases k
    · exact Name.forcesEq_refl _ _
    · exact Name.forcesEq_refl _ _
    · exact Name.forcesEq_mono hr he
  · intro k; exact k.elim0

variable [OrderTop P] {K : Type u}

private theorem indexed_value (v : K → ZFSet.{u}) (ρ : α → AllNames P) (d g y : α) (p : P)
    (hd : (ρ d).1 = check (ZFSet.range v)) (h : Holds (AllNames P) (exIn d fun t j => isValue (t y) (t g) j) ρ p) :
    ∀ q ≤ p, ∃ r ≤ q, ∃ k, ForcedValue (ρ g).1 (check (v k)) (ρ y).1 r := by
  intro q hq
  obtain ⟨t,ht,i,hi,hx⟩ := (holds_exIn _ _ ρ p).1 h q hq
  have val := (holds_isValue (addArg ρ i) (.inl y) (.inl g) (.inr ()) t).1 hx
  rw [hd,check_eq] at hi
  obtain ⟨r,hr,j,_,he⟩ := hi t le_rfl
  have hj := ((equivShrink (ZFSet.range v).toSet).symm j).2
  obtain ⟨k,hk⟩ := ZFSet.mem_range.1 hj
  exact ⟨r,hr.trans ht,k,val.congr_index hr (hk.symm ▸ he)⟩

private theorem hull_step (v : K → ZFSet.{u}) (ρ : α → AllNames P) (d g y : α)
    (hd : (ρ d).1 = check (ZFSet.range v)) (p₀ : P)
    (h : Holds (AllNames P) (enumeratesHullF d g y) ρ p₀)
    (k : K) (x : Name P) (p : P) (hp : p ≤ p₀) (hx : ForcedValue (ρ g).1 (check (v k)) x p)
    (i : x.index) (q : P) (hq : q ≤ p) (hi : q ≤ x.condition i) :
    ∃ r ≤ q, ∃ l, ForcedValue (ρ g).1 (check (v l)) (x.child i) r := by
  have htrans := ((holds_inf _ _ ρ p₀).1 h).2
  let ck := asName (check (v k) : Name P)
  have hm : Name.ForcesMem ck.1 (ρ d).1 p := by
    rw [hd]; exact (Name.forcesMem_check_iff _ _ _).2 (ZFSet.mem_range.2 ⟨k,rfl⟩)
  have h₁ := (holds_allSets _ ρ p₀).1 htrans ck p hp hm
  let η := addArg (addArg ρ ck) (asName x)
  have h₂ := (holds_allSets _ (addArg ρ ck) p).1 h₁ (asName x) p le_rfl
    ((holds_isValue η (.inr ()) (.inl (.inl g)) (.inl (.inr ())) p).2 hx)
  have hm' : Name.ForcesMem (x.child i) x q := by
    cases x with | mk I c s => exact Name.forcesMem_of_tag c s i hi
  let θ := addArg η (asName (x.child i))
  have h₃ := (holds_allSets _ η p).1 h₂ (asName (x.child i)) q hq hm'
  exact indexed_value v θ (.inl (.inl (.inl d))) (.inl (.inl (.inl g))) (.inr ()) q hd h₃ q le_rfl

/-- The condition 1 forces τ to have hereditary size at most the cardinal of the ground ordinal. -/
def ForcedHereditary (d : ZFSet.{u}) (τ : Name P) : Prop :=
  Holds (AllNames P) (isHereditary (false : Bool) true) (Bool.rec (asName (check d)) (asName τ)) ⊤

end
end Forcing.SetFormula

namespace Forcing
open Set Cardinal SetFormula Extraction.InternalSets
universe u
variable {P : Type u} [Preorder P] [OrderTop P]

/-- Lemma 3.1(2), the single name in the ground H(κ⁺) forced equal to τ. -/
theorem exists_small_name_of_forced_hereditary {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (w : P → ZFSet.{u}) (hw : Function.Injective w) (hP : HasHereditarySizeLE κ (ZFSet.range w))
    (τ : Name P) (hτ : ForcedHereditary (ZFSet.range (ordinalValue (K := κ.ord.toType))) τ) :
    ∃ σ : Name P, HasHereditarySizeLE κ (σ.code w) ∧ Name.ForcesEq τ σ ⊤ := by
  let v := ordinalValue (K := κ.ord.toType)
  let ρ : Bool → AllNames P := Bool.rec (asName (check (ZFSet.range v) : Name P)) (asName τ)
  apply exists_small_mix hκ w hw hP τ
  intro p
  obtain ⟨q,hq,g,hg⟩ := (holds_exSets _ ρ (⊤ : P)).1 hτ p le_top
  let η := addArg ρ g
  let d : Bool ⊕ Unit := .inl false
  let x : Bool ⊕ Unit := .inl true
  let r : Bool ⊕ Unit := .inr ()
  have hm := ((holds_inf _ _ η q).1 hg).1
  obtain ⟨s,hs,k,hk⟩ := indexed_value v η d r x q rfl hm q le_rfl
  refine ⟨s,hs.trans hq,?_⟩
  exact small_name_of_indexed_hull hκ (Cardinal.mk_ord_toType κ).le w hw hP q
    (fun l z t => ForcedValue g.1 (check (v l)) z t) (fun _ _ _ _ _ h h' => h.unique h')
    (hull_step v η d r x rfl q hg) τ k s hs hk

end Forcing
