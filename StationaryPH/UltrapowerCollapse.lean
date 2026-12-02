import StationaryPH.Ultrapower
import StationaryPH.Hereditary
import Mathlib.Order.Filter.CountableInter

namespace Extraction.InternalSets
open Set Filter
universe u
noncomputable section
variable {K : Type u} [LinearOrder K] {M : Set ZFSet.{u}} {v : K → ZFSet.{u}}
    (U : NormalMUltrafilter M v)

namespace NormalMUltrafilter

/-- Membership modulo the filter on representatives. -/
def rel (f g : InternalFunction M v) : Prop := ∀ᶠ x in U.filter, f.1 x ∈ g.1 x

/-- Well-foundedness from countable completeness on internally coded subsets. -/
theorem wellFounded (hM : SeparationReplacement M) (hK : ZFSet.range v ∈ M) (hv : Function.Injective v)
    (hcount : ∀ A : ℕ → Set K, (∀ n, subsetCode v (A n) ∈ M) → (∀ n, A n ∈ U.filter) → (⋂ n, A n).Nonempty) :
    WellFounded U.rel := by
  apply WellFounded.wellFounded_iff_no_descending_seq.2
  refine ⟨fun ⟨f,hf⟩ => ?_⟩
  let A (n : ℕ) := {x | (f (n+1)).1 x ∈ (f n).1 x}
  obtain ⟨x,hx⟩ := hcount A (fun n => hM.sep_mem hK ((f (n+1)).term hv) ((f n).term hv)) hf
  exact (WellFounded.wellFounded_iff_no_descending_seq.1 ZFSet.mem_wf).elim
    ⟨fun n => (f n).1 x,mem_iInter.1 hx⟩

theorem wellFounded_of_countableInter (hM : SeparationReplacement M) (hK : ZFSet.range v ∈ M)
    (hv : Function.Injective v) [CountableInterFilter U.filter] : WellFounded U.rel := by
  letI := U.proper
  exact U.wellFounded hM hK hv fun _ _ ha => Filter.nonempty_of_mem (countable_iInter_mem.2 ha)

/-- The instance of Choice and Replacement for a witness to inequality. -/
def HasWitness (M : Set ZFSet.{u}) (v : K → ZFSet.{u}) : Prop :=
  ∀ f g : InternalFunction M v, ∃ k : InternalFunction M v, ∀ x, f.1 x ≠ g.1 x →
    ¬ (k.1 x ∈ f.1 x ↔ k.1 x ∈ g.1 x)

/-- A choice function in M for the nonempty members of every family in M. -/
def ChoiceFunctions (M : Set ZFSet.{u}) : Prop :=
  ∀ A ∈ M, ∃ (c : A.toSet → ZFSet.{u}), graph Subtype.val c ∈ M ∧
    ∀ y : A.toSet, y.1.Nonempty → c y ∈ y.1

omit [LinearOrder K] in
theorem hasWitness_of_choice (hM : SeparationReplacement M) (hK : ZFSet.range v ∈ M)
    (hv : Function.Injective v) (hchoice : ChoiceFunctions M) : HasWitness M v := by
  intro f g
  let d (x : K) := (f.1 x \ g.1 x) ∪ (g.1 x \ f.1 x)
  have hd : Term M v d := .union (.diff (f.term hv) (g.term hv)) (.diff (g.term hv) (f.term hv))
  obtain ⟨c,hc,hc'⟩ := hchoice _ (hM.image_mem hK hd)
  let R := graph Subtype.val c
  let k := InternalFunction.ofTerm hM hK (Term.app (.param hc) hd)
  refine ⟨k,fun x he => ?_⟩
  let y : (ZFSet.range d).toSet := ⟨d x,ZFSet.mem_range.2 ⟨x,rfl⟩⟩
  have hy : (d x).Nonempty := by
    by_contra! hn
    apply he; apply ZFSet.ext; intro z
    constructor
    · intro h; by_contra h'
      exact hn ⟨z,ZFSet.mem_union.2 (Or.inl (ZFSet.mem_diff.2 ⟨h,h'⟩))⟩
    · intro h; by_contra h'
      exact hn ⟨z,ZFSet.mem_union.2 (Or.inr (ZFSet.mem_diff.2 ⟨h,h'⟩))⟩
  have hk : k.1 x = c y := valueAt_graph Subtype.val_injective y
  rcases ZFSet.mem_union.1 (hc' y hy) with h | h
  · obtain ⟨hf,hg⟩ := ZFSet.mem_diff.1 h
    exact fun hiff => hg (hk ▸ (hiff.1 (hk.symm ▸ hf)))
  · obtain ⟨hg,hf⟩ := ZFSet.mem_diff.1 h
    exact fun hiff => hf (hk ▸ (hiff.2 (hk.symm ▸ hg)))

theorem extensional (hM : SeparationReplacement M) (hK : ZFSet.range v ∈ M)
    (hv : Function.Injective v) (hw : HasWitness M v) (f g : InternalFunction M v)
    (h : ∀ k, U.rel k f ↔ U.rel k g) : f.1 =ᶠ[U.filter] g.1 := by
  letI := U.proper
  by_contra he
  obtain ⟨k,hk⟩ := hw f g
  rcases U.decide _ (hM.sep_eq hK (f.term hv) (g.term hv)) with H | H
  · exact he H
  have hne : ∀ᶠ x in U.filter, f.1 x ≠ g.1 x := H
  rcases U.decide _ (hM.sep_mem hK (k.term hv) (f.term hv)) with ha | ha
  · have hf : U.rel k f := ha
    obtain ⟨x,hx,hf',hg'⟩ := (hne.and (hf.and ((h k).1 hf))).exists
    exact hk x hx ⟨fun _ => hg',fun _ => hf'⟩
  · have hn : ∀ᶠ x in U.filter, k.1 x ∉ f.1 x := ha
    have hg : U.rel k g := (hne.and hn).mono fun x hx => by
      by_contra hn'
      exact hk x hx.1 ⟨fun z => (hx.2 z).elim,fun z => (hn' z).elim⟩
    obtain ⟨_,hn',hf'⟩ := (hn.and ((h k).2 hg)).exists
    exact hn' hf'

omit [LinearOrder K] in
private theorem small_functions [Small.{u} M] (hv : Function.Injective v) :
    Small.{u} (InternalFunction M v) := by
  let t (f : InternalFunction M v) : M := ⟨graph v f.1,f.2⟩
  apply small_of_injective (f := t)
  intro f g he
  apply Subtype.ext; funext x
  exact (valueAt_graph hv x).symm.trans ((congrArg (fun z => valueAt z (v x)) (congrArg Subtype.val he)).trans
    (valueAt_graph hv x))

private def value [Small.{u} (InternalFunction M v)] (h : WellFounded U.rel) (f : InternalFunction M v) : ZFSet.{u} :=
  let e := equivShrink.{u} (InternalFunction M v)
  collapse (fun a b => U.rel (e.symm a) (e.symm b)) (InvImage.wf e.symm h) (e f)

private theorem mem_value [Small.{u} (InternalFunction M v)] (h : WellFounded U.rel)
    (f : InternalFunction M v) (z : ZFSet.{u}) : z ∈ U.value h f ↔ ∃ g, U.rel g f ∧ U.value h g = z := by
  let e := equivShrink.{u} (InternalFunction M v)
  rw [value,mem_collapse]
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨e.symm g,by simpa [e] using hg,by simp [value,e]⟩
  · rintro ⟨g,hg,rfl⟩
    exact ⟨e g,by simpa [e] using hg,rfl⟩

private theorem value_eq_iff [Small.{u} (InternalFunction M v)] (h : WellFounded U.rel)
    (hM : SeparationReplacement M) (hK : ZFSet.range v ∈ M) (hv : Function.Injective v)
    (hw : HasWitness M v) (f g : InternalFunction M v) : U.value h f = U.value h g ↔ f.1 =ᶠ[U.filter] g.1 := by
  constructor
  · induction f using h.induction generalizing g with
    | h f ih =>
      intro he
      apply U.extensional hM hK hv hw f g
      intro k
      constructor
      · intro hk
        have hz : U.value h k ∈ U.value h g := he ▸ (U.mem_value h f _).2 ⟨k,hk,rfl⟩
        obtain ⟨k',hk',he'⟩ := (U.mem_value h g _).1 hz
        exact ((ih k hk k' he'.symm).and hk').mono fun x hx => hx.1 ▸ hx.2
      · intro hk
        have hz : U.value h k ∈ U.value h f := he.symm ▸ (U.mem_value h g _).2 ⟨k,hk,rfl⟩
        obtain ⟨k',hk',he'⟩ := (U.mem_value h f _).1 hz
        exact ((ih k' hk' k he').and hk').mono fun x hx => hx.1 ▸ hx.2
  · intro he
    apply ZFSet.ext; intro z
    rw [U.mem_value h f z,U.mem_value h g z]
    exact ⟨fun ⟨k,hk,hz⟩ => ⟨k,(he.and hk).mono fun x hx => hx.1 ▸ hx.2,hz⟩,
      fun ⟨k,hk,hz⟩ => ⟨k,(he.symm.and hk).mono fun x hx => hx.1 ▸ hx.2,hz⟩⟩

/-- The transitive collapse of the well-founded M-ultrapower. -/
def toTransitive [Small.{u} M] (hM : SeparationReplacement M) (hK : ZFSet.range v ∈ M)
    (hv : Function.Injective v) (hw : HasWitness M v) (h : WellFounded U.rel) : TransitiveUltrapower U := by
  letI := small_functions (M := M) hv
  refine ⟨U.value h,U.value_eq_iff h hM hK hv hw,?_,?_⟩
  · intro f g
    rw [U.mem_value]
    constructor
    · rintro ⟨f',hf,he⟩
      exact (((U.value_eq_iff h hM hK hv hw f' f).1 he).and hf).mono fun x hx => hx.1 ▸ hx.2
    · exact fun hf => ⟨f,hf,rfl⟩
  · intro z f hz
    obtain ⟨g,_,he⟩ := (U.mem_value h f z).1 hz
    exact ⟨g,he⟩

/-- The normal ultrapower of a set-sized model with Choice and countable
completeness on its subsets of κ. -/
def ultrapower [Small.{u} M] (hM : SeparationReplacement M) (hK : ZFSet.range v ∈ M)
    (hv : Function.Injective v) (hchoice : ChoiceFunctions M)
    (hcount : ∀ A : ℕ → Set K, (∀ n, subsetCode v (A n) ∈ M) → (∀ n, A n ∈ U.filter) → (⋂ n, A n).Nonempty) :
    TransitiveUltrapower U :=
  U.toTransitive hM hK hv (hasWitness_of_choice hM hK hv hchoice) (U.wellFounded hM hK hv hcount)

def ultrapower_of_closedOmega [Small.{u} M] (hM : SeparationReplacement M) (hK : ZFSet.range v ∈ M)
    (hv : Function.Injective v) (hchoice : ChoiceFunctions M) (hω : ClosedOmega M)
    (hcomplete : ∀ A : ℕ → Set K, graph natCode (fun n => subsetCode v (A n)) ∈ M →
      (∀ n, A n ∈ U.filter) → (⋂ n, A n) ∈ U.filter) : TransitiveUltrapower U := by
  letI := U.proper
  exact U.ultrapower hM hK hv hchoice fun A hA h => Filter.nonempty_of_mem (hcomplete A (hω _ hA) h)

end NormalMUltrafilter
end
end Extraction.InternalSets
