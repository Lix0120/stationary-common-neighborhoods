import StationaryPH.Forcing.HereditaryFormula
import StationaryPH.Forcing.OrdinalPairing
import StationaryPH.Forcing.ExtensionAxioms

namespace Forcing.SetFormula
open Set Cardinal FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {κ : Cardinal.{u}}
local notation "Vκ" => κ.ord.toType
local notation "vκ" => (ordinalValue (K := Vκ))
local notation "Dκ" => ZFSet.range vκ
local notation "Tκ" => hereditarySets M Vκ

namespace Enumeration

def identity (modM : ZFCMinus M) (hd : Dκ ∈ M) : Enumeration M vκ vκ :=
  ⟨Function.Embedding.refl _,modM.termImage_mem hd (Term.pair .input .input)⟩

def join (modM : ZFCMinus M) (hκ : ℵ₀ ≤ κ) (hd : Dκ ∈ M) {I J : Type u}
    {f : I → ZFSet.{u}} {g : J → ZFSet.{u}} (F : Enumeration M vκ f) (B : Enumeration M vκ g) :
    Enumeration M vκ (Sum.elim f g) := by
  letI : Infinite Vκ := Cardinal.infinite_iff.mpr (by simpa using hκ)
  apply Classical.choice
  obtain ⟨a,b,hab⟩ := exists_pair_ne Vκ
  have h (i : Vκ) : vκ i ∈ M := modM.transitive hd (ZFSet.mem_range.2 ⟨i,rfl⟩)
  exact ⟨sum modM ordinalValue_injective (OrdinalPairing.pairing hκ).toEquiv (OrdinalPairing.graph_mem modM hκ hd)
    a b hab (h a) (h b) F B⟩

def one (modM : ZFCMinus M) (hκ : ℵ₀ ≤ κ) (hd : Dκ ∈ M) {z : ZFSet.{u}} (hz : z ∈ M) :
    Enumeration M vκ (fun _ : PUnit.{u+1} => z) := by
  letI : Infinite Vκ := Cardinal.infinite_iff.mpr (by simpa using hκ)
  let a : Vκ := Classical.choice inferInstance
  exact single modM hz a (modM.transitive hd (ZFSet.mem_range.2 ⟨a,rfl⟩))

/-- An internally indexed family of hereditarily small values has hereditarily small range. -/
theorem hereditary_range (modM : ZFCMinus M) (hκ : ℵ₀ ≤ κ) (hd : Dκ ∈ M)
    {I : Type u} {f : I → ZFSet.{u}} (F : Enumeration M vκ f) (hf : ∀ i, f i ∈ Tκ) :
    ZFSet.range f ∈ Tκ := by
  let B : M := ⟨ZFSet.range f,F.range_mem modM⟩
  let φ : Fml (Unit ⊕ (Unit ⊕ Unit)) := enumeratesHullF (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inl ())) (Sum.inl ())
  have hm (x g : M) : φ.Realize (relationEnv x g (fun _ => (⟨Dκ,hd⟩ : M))) ↔ EnumeratesHull Dκ g.1 x.1 :=
    realize_enumeratesHullF modM _ _ _ _
  obtain ⟨g,hg,hgood⟩ := modM.uniformize φ (fun _ => (⟨Dκ,hd⟩ : M)) B (by
    intro x hx
    obtain ⟨i,hi⟩ := ZFSet.mem_range.1 hx
    obtain ⟨r,hr⟩ := (hereditary_iff_enumeratesHull modM hd x.1).1 (hi ▸ hf i)
    exact ⟨r,(hm _ _).2 hr⟩)
  let fi (i : I) : B.1.toSet := ⟨f i,ZFSet.mem_range.2 ⟨i,rfl⟩⟩
  let r := graph Subtype.val (fun i => (g i).1)
  let a (p : I × Vκ) := valueAt (g (fi p.1)).1 (vκ p.2)
  have good (i : I) : EnumeratesHull Dκ (g (fi i)).1 (f i) := (hm _ _).1 (hgood (fi i))
  let E := F.prod modM ordinalValue_injective (OrdinalPairing.pairing hκ).toEquiv
    (OrdinalPairing.graph_mem modM hκ hd) (identity modM hd)
  have t : Term M (prodCode f vκ) a := by
    have t := (Term.app (Term.app (Term.param (v := prodCode f vκ) hg) Term.input.first) Term.input.second)
    have eval (i : I) : valueAt r (f i) = (g (fi i)).1 := valueAt_graph Subtype.val_injective (fi i)
    change Term M (prodCode f vκ) (fun p => valueAt (valueAt r (firstCoord (prodCode f vκ p))) (secondCoord (prodCode f vκ p))) at t
    simpa only [prodCode,firstCoord_pair,secondCoord_pair,eval,a] using t
  let C := join modM hκ hd (one modM hκ hd B.2) (E.map modM t)
  apply C.hereditary modM B.1 ⟨Sum.inl PUnit.unit,rfl⟩
  rintro (_ | ⟨i,j⟩) z hz
  · obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hz
    obtain ⟨k,hk,he⟩ := (good i).1
    obtain ⟨k,rfl⟩ := ZFSet.mem_range.1 hk
    exact ⟨.inr (i,k),he⟩
  · obtain ⟨k,hk,he⟩ := (good i).2 (vκ j) (ZFSet.mem_range.2 ⟨j,rfl⟩) z hz
    obtain ⟨k,rfl⟩ := ZFSet.mem_range.1 hk
    exact ⟨.inr (i,k),he⟩

/-- The elements of A are internally enumerated by a subset of κ. -/
def elements (modM : ZFCMinus M) {A : ZFSet.{u}} (hA : A ∈ Tκ) :
    Enumeration M vκ (groundElement A) := by
  classical
  apply Classical.choice
  obtain ⟨S,hS,f,hf,hg,⟨k,hk⟩,ht⟩ := hA
  let I := Shrink.{u} A.toSet
  have h (i : I) : ∃ j, f j = groundElement A i :=
    ht k _ (hk.symm ▸ ((equivShrink A.toSet).symm i).2)
  let j (i : I) := (h i).choose
  have hj (i) : f (j i) = groundElement A i := (h i).choose_spec
  have hi : Function.Injective (groundElement A) := Subtype.val_injective.comp (equivShrink A.toSet).symm.injective
  let b : I ↪ Vκ := ⟨fun i => (j i).1,fun i i' he => hi ((hj i).symm.trans ((congrArg f (Subtype.ext he)).trans (hj i')))⟩
  let w (k : S) := vκ k.1
  let G := graph w f
  let R := graph (vκ ∘ b) (groundElement A)
  have ha : A ∈ M := modM.transitive (show ZFSet.range f ∈ M by simpa only [graphRange_graph] using modM.separationReplacement.range_mem hg)
    (ZFSet.mem_range.2 ⟨k,hk⟩)
  let φ : Fml (Unit ⊕ Unit) := exIn (Sum.inr ()) fun i y => exSets fun j x => isPair (j (i (Sum.inl ()))) x (j y)
  have Hm := modM.toSeparation.sep_mem modM.transitive φ (fun _ => (⟨A,ha⟩ : M)) hg
    (fun z => z ∈ R) (by
      intro z hz
      obtain ⟨s,hs⟩ := ZFSet.mem_range.1 hz
      simp only [φ,realize_exIn modM.transitive,realize_exSets,realize_isPair modM.transitive,extend,Sum.elim_inr,Sum.elim_inl,exists_prop]
      constructor
      · rintro ⟨y,hy,x,he⟩
        obtain ⟨_,hsy⟩ := ZFSet.pair_inj.1 (hs.trans he)
        let i : I := equivShrink A.toSet ⟨y,hy⟩
        have hi' : groundElement A i = y := by simp [i,groundElement]
        have hji : j i = s := hf ((hj i).trans (hi'.trans hsy.symm))
        exact ZFSet.mem_range.2 ⟨i,by change ZFSet.pair (vκ (j i).1) (groundElement A i) = z.1; rw [hji,hi',← hsy]; exact hs⟩
      · intro hR
        obtain ⟨i,hi'⟩ := ZFSet.mem_range.1 hR
        exact ⟨groundElement A i,((equivShrink A.toSet).symm i).2,
          ⟨vκ (b i),modM.transitive hS (mem_subsetCode.2 ⟨b i,(j i).2,rfl⟩)⟩,hi'.symm⟩)
  have eqn : G.sep (fun z => z ∈ R) = R := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_sep]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 h
    exact ZFSet.mem_range.2 ⟨j i,congrArg (ZFSet.pair (vκ (b i))) (hj i)⟩
  refine ⟨⟨b,?_⟩⟩
  change R ∈ M
  exact eqn ▸ Hm

end Enumeration

theorem hereditary_carrier (modM : ZFCMinus M) (hκ : ℵ₀ ≤ κ) (hd : Dκ ∈ M) : Dκ ∈ Tκ := by
  let F := Enumeration.identity modM hd
  apply F.hereditary_range modM hκ hd
  intro i
  apply F.hereditary modM (vκ i) ⟨i,rfl⟩
  intro j z hz
  obtain ⟨k,_,rfl⟩ := mem_ordinalValue_iff.1 hz
  exact ⟨k,rfl⟩

theorem hereditary_pair (modM : ZFCMinus M) (hκ : ℵ₀ ≤ κ) (hd : Dκ ∈ M) {x y : ZFSet.{u}}
    (hx : x ∈ Tκ) (hy : y ∈ Tκ) : ({x,y} : ZFSet) ∈ Tκ := by
  let f := fun _ : PUnit.{u+1} => x
  let g := fun _ : PUnit.{u+1} => y
  let E := Enumeration.join modM hκ hd (Enumeration.one modM hκ hd (hereditarySets_subset modM hx))
    (Enumeration.one modM hκ hd (hereditarySets_subset modM hy))
  have h := E.hereditary_range modM hκ hd (fun i => by cases i with | inl _ => exact hx | inr _ => exact hy)
  have he : ZFSet.range (Sum.elim f g) = ({x,y} : ZFSet) := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_range,ZFSet.mem_pair]
    exact ⟨fun ⟨i,hi⟩ => by cases i with | inl _ => exact Or.inl hi.symm | inr _ => exact Or.inr hi.symm,
      fun h => h.elim (fun he => ⟨.inl .unit,he.symm⟩) (fun he => ⟨.inr .unit,he.symm⟩)⟩
  exact he ▸ h

theorem hereditary_orderedPair (modM : ZFCMinus M) (hκ : ℵ₀ ≤ κ) (hd : Dκ ∈ M) {x y : ZFSet.{u}}
    (hx : x ∈ Tκ) (hy : y ∈ Tκ) : ZFSet.pair x y ∈ Tκ :=
  hereditary_pair modM hκ hd (by simpa using hereditary_pair modM hκ hd hx hx) (hereditary_pair modM hκ hd hx hy)

theorem hereditary_union (modM : ZFCMinus M) (hκ : ℵ₀ ≤ κ) (hd : Dκ ∈ M) {x : ZFSet.{u}} (hx : x ∈ Tκ) :
    ZFSet.sUnion x ∈ Tκ := by
  obtain ⟨S,hs,f,hf,hg,⟨a,ha⟩,ht⟩ := hx
  let E : Enumeration M vκ f := ⟨Function.Embedding.subtype S,hg⟩
  have hT := E.hereditary_range modM hκ hd (fun i => ⟨S,hs,f,hf,hg,⟨i,rfl⟩,ht⟩)
  have hxM := modM.transitive (E.range_mem modM) (ZFSet.mem_range.2 ⟨a,ha⟩)
  apply hereditary_of_subset modM hT (modM.union_mem hxM)
  intro z hz
  obtain ⟨y,hy,hz⟩ := ZFSet.mem_sUnion.1 hz
  obtain ⟨i,rfl⟩ := ht a y (ha.symm ▸ hy)
  exact ZFSet.mem_range.2 (ht i z hz)

theorem hereditary_product (modM : ZFCMinus M) (hκ : ℵ₀ ≤ κ) (hd : Dκ ∈ M) {x y : ZFSet.{u}}
    (hx : x ∈ Tκ) (hy : y ∈ Tκ) : ZFSet.prod x y ∈ Tκ := by
  let F := Enumeration.elements modM hx
  let B := Enumeration.elements modM hy
  have E := F.prod modM ordinalValue_injective (OrdinalPairing.pairing hκ).toEquiv (OrdinalPairing.graph_mem modM hκ hd) B
  have h := E.hereditary_range modM hκ hd (fun p => hereditary_orderedPair modM hκ hd
    (hereditarySets_transitive hx ((equivShrink x.toSet).symm p.1).2)
    (hereditarySets_transitive hy ((equivShrink y.toSet).symm p.2).2))
  simpa only [range_prodCode,range_groundElement] using h

theorem omega_subset_carrier (hκ : ℵ₀ ≤ κ) : ZFSet.omega ⊆ Dκ := by
  letI : Infinite Vκ := Cardinal.infinite_iff.mpr (by simpa using hκ)
  letI := Cardinal.noMaxOrder hκ
  have h (n : ℕ) : ∃ i : Vκ, vκ i = natCode n := by
    induction n with
    | zero =>
      let b := wellFounded_lt.min (univ : Set Vκ) univ_nonempty
      refine ⟨b,(ZFSet.eq_empty _).2 (fun z hz => ?_)⟩
      obtain ⟨j,hj,_⟩ := mem_ordinalValue_iff.1 hz
      exact wellFounded_lt.not_lt_min _ univ_nonempty (mem_univ j) hj
    | succ n ih =>
      obtain ⟨i,hi⟩ := ih
      have hpos : (Ioi i).Nonempty := exists_gt i
      let b := wellFounded_lt.min (Ioi i) hpos
      have hb : i < b := wellFounded_lt.min_mem _ hpos
      refine ⟨b,?_⟩
      apply ZFSet.ext; intro z; rw [Coding.natCode_succ,ZFSet.mem_insert_iff,← hi,mem_ordinalValue_iff]
      constructor
      · rintro ⟨j,hj,rfl⟩
        rcases lt_trichotomy j i with h|rfl|h
        · exact Or.inr (ordinalValue_mem_of_lt h)
        · exact Or.inl rfl
        · exact (wellFounded_lt.not_lt_min _ hpos h hj).elim
      · rintro (rfl | hz)
        · exact ⟨i,hb,rfl⟩
        · obtain ⟨j,hj,rfl⟩ := mem_ordinalValue_iff.1 hz; exact ⟨j,hj.trans hb,rfl⟩
  intro z
  induction z using Quotient.inductionOn with | _ b =>
    rintro ⟨⟨n⟩,hn⟩
    obtain ⟨i,hi⟩ := h n
    exact ZFSet.mem_range.2 ⟨i,hi.trans (ZFSet.sound hn).symm⟩

end
end Forcing.SetFormula
