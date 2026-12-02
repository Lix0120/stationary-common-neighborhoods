import StationaryPH.InternalCodes
import Mathlib.Order.Filter.Germ.Basic

namespace Extraction.InternalSets
open Set Filter
universe u
noncomputable section

/-- The functions on κ whose graphs are in M. -/
abbrev InternalFunction (M : Set ZFSet.{u}) {K : Type u} (v : K → ZFSet.{u}) :=
  {f : K → ZFSet.{u} // graph v f ∈ M}

namespace InternalFunction
variable {M : Set ZFSet.{u}} {K : Type u} {v : K → ZFSet.{u}}

def ofTerm (hM : SeparationReplacement M) (hK : ZFSet.range v ∈ M)
    {f : K → ZFSet.{u}} (hf : Term M v f) : InternalFunction M v :=
  ⟨f,hM.image_mem hK (.pair .input hf)⟩

theorem term (hv : Function.Injective v) (f : InternalFunction M v) : Term M v f.1 := by
  simpa only [valueAt_graph hv] using (Term.app (.param f.2) (.input (W := M) (v := v)))

private theorem graph_restrict (hM : SeparationReplacement M) (hv : Function.Injective v)
    {A : Set K} (hA : subsetCode v A ∈ M) (f : InternalFunction M v) :
    graph (fun x : A => v x) (fun x : A => f.1 x) ∈ M :=
  hM.image_mem hA (.pair .input ((f.term hv).subst Subtype.val .input))

theorem graph_piecewise (hM : SeparationReplacement M) (hK : ZFSet.range v ∈ M)
    (hv : Function.Injective v) {A : Set K} [DecidablePred (· ∈ A)] (hA : subsetCode v A ∈ M)
    (f g : InternalFunction M v) : graph v (A.piecewise f.1 g.1) ∈ M := by
  have hac : subsetCode v Aᶜ ∈ M := by
    rw [compl_eq_univ_diff,subsetCode_diff hv,← range_eq_subsetCode]
    exact hM.diff_mem hK hA
  have he : graph v (A.piecewise f.1 g.1) =
      graph (fun x : A => v x) (fun x : A => f.1 x) ∪
      graph (fun x : (Aᶜ : Set K) => v x) (fun x : (Aᶜ : Set K) => g.1 x) := by
    apply ZFSet.ext; intro z
    simp only [graph,ZFSet.mem_range,ZFSet.mem_union]
    constructor
    · rintro ⟨a,rfl⟩
      by_cases h : a ∈ A
      · exact Or.inl ⟨⟨a,h⟩,congrArg (ZFSet.pair (v a)) (piecewise_eq_of_mem A _ _ h).symm⟩
      · exact Or.inr ⟨⟨a,h⟩,congrArg (ZFSet.pair (v a)) (piecewise_eq_of_not_mem A _ _ h).symm⟩
    · rintro (⟨a,rfl⟩ | ⟨a,rfl⟩)
      · exact ⟨a,congrArg (ZFSet.pair (v a)) (piecewise_eq_of_mem A _ _ a.2)⟩
      · exact ⟨a,congrArg (ZFSet.pair (v a)) (piecewise_eq_of_not_mem A _ _ a.2)⟩
  rw [he,← ZFSet.sUnion_pair]
  exact hM.sUnion_mem (hM.pair_mem (graph_restrict hM hv hA f) (graph_restrict hM hv hac g))

end InternalFunction

/-- A normal M-ultrafilter. Decisions and normality are only required for sets
and functions whose codes are in M. -/
structure NormalMUltrafilter (M : Set ZFSet.{u}) {K : Type u} [LinearOrder K]
    (v : K → ZFSet.{u}) where
  filter : Filter K
  proper : NeBot filter
  decide : ∀ A : Set K, subsetCode v A ∈ M → A ∈ filter ∨ Aᶜ ∈ filter
  tails : ∀ a : K, ∀ᶠ x in filter, a < x
  normal : ∀ f : InternalFunction M v, (∀ᶠ x in filter, f.1 x ∈ v x) →
    ∃ a, f.1 =ᶠ[filter] fun _ => v a

/-- A transitive presentation of the ultrapower of M by U. -/
structure TransitiveUltrapower {M : Set ZFSet.{u}} {K : Type u} [LinearOrder K]
    {v : K → ZFSet.{u}} (U : NormalMUltrafilter M v) where
  val : InternalFunction M v → ZFSet.{u}
  eq_iff : ∀ f g, val f = val g ↔ f.1 =ᶠ[U.filter] g.1
  mem_iff : ∀ f g, val f ∈ val g ↔ ∀ᶠ x in U.filter, f.1 x ∈ g.1 x
  transitive : ∀ {a f}, a ∈ val f → ∃ g, val g = a

namespace TransitiveUltrapower
variable {M : Set ZFSet.{u}} {K : Type u} [LinearOrder K] {v : K → ZFSet.{u}}
    {U : NormalMUltrafilter M v} (N : TransitiveUltrapower U)

def setoid (U : NormalMUltrafilter M v) : Setoid (InternalFunction M v) :=
  Setoid.comap Subtype.val (Filter.germSetoid U.filter ZFSet)

def embedding : Quotient (setoid U) ↪ ZFSet.{u} where
  toFun := Quotient.lift N.val fun f g h => (N.eq_iff f g).2 h
  inj' := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ f =>
      induction b using Quotient.inductionOn with
      | _ g => exact fun h => Quotient.sound ((N.eq_iff f g).1 h)

variable (hM : SeparationReplacement M) (hK : ZFSet.range v ∈ M)

def const (x : ZFSet.{u}) (hx : x ∈ M) : InternalFunction M v :=
  .ofTerm hM hK (.param hx)

def identity : InternalFunction M v := .ofTerm hM hK .input

/-- The ultrapower embedding on the sets in M. -/
def j (x : ZFSet.{u}) (hx : x ∈ M) : ZFSet.{u} := N.val (const hM hK x hx)

omit [LinearOrder K] in
include hM hK in
theorem coordinate_mem (a : K) : v a ∈ M :=
  hM.transitive hK (ZFSet.mem_range.2 ⟨a,rfl⟩)

variable {hM hK}

private theorem val_upair (hv : Function.Injective v) (f g : InternalFunction M v) :
    N.val (.ofTerm hM hK (.upair (f.term hv) (g.term hv))) = ({N.val f,N.val g} : ZFSet) := by
  apply ZFSet.ext; intro z
  rw [ZFSet.mem_pair]
  constructor
  · intro hz
    obtain ⟨k,rfl⟩ := N.transitive hz
    have hk : ∀ᶠ x in U.filter, k.1 x = f.1 x ∨ k.1 x = g.1 x :=
      ((N.mem_iff _ _).1 hz).mono fun x h => ZFSet.mem_pair.1 h
    rcases U.decide _ (hM.sep_eq hK (k.term hv) (f.term hv)) with h | h
    · exact Or.inl ((N.eq_iff k f).2 h)
    · have hn : ∀ᶠ x in U.filter, k.1 x ≠ f.1 x := h
      exact Or.inr ((N.eq_iff k g).2 (hk.mp (hn.mono fun _ hneq hd => hd.resolve_left hneq)))
  · rintro (rfl | rfl)
    · exact (N.mem_iff _ _).2 (.of_forall fun _ => ZFSet.mem_pair.2 (Or.inl rfl))
    · exact (N.mem_iff _ _).2 (.of_forall fun _ => ZFSet.mem_pair.2 (Or.inr rfl))

private theorem val_pair (hv : Function.Injective v) (f g : InternalFunction M v) :
    N.val (.ofTerm hM hK (.pair (f.term hv) (g.term hv))) = ZFSet.pair (N.val f) (N.val g) := by
  let s := InternalFunction.ofTerm hM hK (.upair (f.term hv) (f.term hv))
  let d := InternalFunction.ofTerm hM hK (.upair (f.term hv) (g.term hv))
  have hs : N.val s = {N.val f} := by simpa [s] using N.val_upair (hM := hM) (hK := hK) hv f f
  have hd : N.val d = ({N.val f,N.val g} : ZFSet) := N.val_upair hv f g
  have he : InternalFunction.ofTerm hM hK (.pair (f.term hv) (g.term hv)) =
      InternalFunction.ofTerm hM hK (.upair (s.term hv) (d.term hv)) := by
    apply Subtype.ext; funext x
    simp only [InternalFunction.ofTerm,s,d,ZFSet.pair,ZFSet.pair_eq_singleton]
  rw [he,N.val_upair hv s d,hs,hd]; rfl

/-- Evaluation of an internal graph at the identity class. -/
theorem eval_identity (hv : Function.Injective v) (f : InternalFunction M v) :
    valueAt (N.j hM hK (graph v f.1) f.2) (N.val (identity hM hK)) = N.val f := by
  let e := identity hM hK
  let g := const hM hK (graph v f.1) f.2
  have hsec : sectionAt (N.val g) (N.val e) = {N.val f} := by
    apply ZFSet.ext; intro z
    rw [mem_sectionAt,ZFSet.mem_singleton]
    constructor
    · intro hz
      obtain ⟨p,hp⟩ := N.transitive hz
      have hz' : ({N.val e,z} : ZFSet) ∈ N.val p := hp ▸ ZFSet.mem_pair.2 (Or.inr rfl)
      obtain ⟨d,hd⟩ := N.transitive hz'
      have hz'' : z ∈ N.val d := hd ▸ ZFSet.mem_pair.2 (Or.inr rfl)
      obtain ⟨k,rfl⟩ := N.transitive hz''
      rw [← N.val_pair (hM := hM) (hK := hK) hv e k] at hz
      exact (N.eq_iff k f).2 (((N.mem_iff _ _).1 hz).mono fun x hx => by
        obtain ⟨a,ha,he⟩ := pair_mem_graph.1 hx
        exact (hv ha ▸ he).symm)
    · rintro rfl
      rw [← N.val_pair (hM := hM) (hK := hK) hv e f]
      exact (N.mem_iff _ _).2 (.of_forall fun x => pair_mem_graph.2 ⟨x,rfl,rfl⟩)
  exact (congrArg ZFSet.sUnion hsec).trans ZFSet.sUnion_singleton

section Ordinals
variable [WellFoundedLT K] {U : NormalMUltrafilter M (ordinalValue (K := K))}
    (N : TransitiveUltrapower U) (hM : SeparationReplacement M)
    (hK : ZFSet.range (ordinalValue (K := K)) ∈ M)

/-- The ultrapower embedding fixes every ordinal below κ. -/
theorem fixed (a : K) : N.j hM hK (ordinalValue a) (coordinate_mem hM hK a) = ordinalValue a := by
  letI := U.proper
  induction a using (wellFounded_lt (α := K)).induction with
  | h a ih =>
    apply ZFSet.ext; intro z
    rw [mem_ordinalValue_iff]
    constructor
    · intro hz
      obtain ⟨g,rfl⟩ := N.transitive hz
      have hg : ∀ᶠ x in U.filter, g.1 x ∈ ordinalValue a := (N.mem_iff _ _).1 hz
      have hreg : ∀ᶠ x in U.filter, g.1 x ∈ ordinalValue x := (hg.and (U.tails a)).mono fun x hx => by
        obtain ⟨b,hb,he⟩ := mem_ordinalValue_iff.1 hx.1
        exact he ▸ ordinalValue_mem_of_lt (hb.trans hx.2)
      obtain ⟨b,hb⟩ := U.normal g hreg
      obtain ⟨x,he,hx⟩ := (hb.and hg).exists
      change g.1 x = ordinalValue b at he
      have hba : b < a := ordinalValue_mem.1 (he ▸ hx)
      exact ⟨b,hba,(ih b hba).symm.trans ((N.eq_iff _ _).2 hb.symm)⟩
    · rintro ⟨b,hb,rfl⟩
      rw [← ih b hb]
      exact (N.mem_iff _ _).2 (.of_forall fun _ => ordinalValue_mem_of_lt hb)

/-- The identity class in the normal ultrapower is κ. -/
theorem identity_eq : N.val (identity hM hK) = subsetCode (ordinalValue (K := K)) univ := by
  apply ZFSet.ext; intro z
  rw [mem_subsetCode]
  constructor
  · intro hz
    obtain ⟨f,rfl⟩ := N.transitive hz
    obtain ⟨a,ha⟩ := U.normal f ((N.mem_iff _ _).1 hz)
    exact ⟨a,trivial,(N.fixed hM hK a).symm.trans ((N.eq_iff _ _).2 ha.symm)⟩
  · rintro ⟨a,_,rfl⟩
    rw [← N.fixed hM hK a]
    exact (N.mem_iff _ _).2 ((U.tails a).mono fun _ h => ordinalValue_mem_of_lt h)

/-- Equation (3.2) for the normal ultrapower. -/
theorem represent {z : ZFSet.{u}} (hz : z ∈ range N.val) :
    ∃ f : InternalFunction M (ordinalValue (K := K)),
      valueAt (N.j hM hK (graph ordinalValue f.1) f.2) (subsetCode (ordinalValue (K := K)) univ) = z := by
  obtain ⟨f,rfl⟩ := hz
  exact ⟨f,N.identity_eq hM hK ▸ N.eval_identity (hM := hM) (hK := hK) ordinalValue_injective f⟩

/-- If z is in j(P), its representative can be chosen with every value in P. -/
theorem represent_mem {P : Type u} (w : P → ZFSet.{u}) (p₀ : P) (hP : ZFSet.range w ∈ M)
    {z : ZFSet.{u}} (hz : z ∈ N.j hM hK (ZFSet.range w) hP) :
    ∃ (f : K → P) (hf : graph ordinalValue (w ∘ f) ∈ M),
      valueAt (N.j hM hK (graph ordinalValue (w ∘ f)) hf) (subsetCode (ordinalValue (K := K)) univ) = z := by
  classical
  obtain ⟨g,rfl⟩ := N.transitive hz
  let A := {x | g.1 x ∈ ZFSet.range w}
  have hA : subsetCode ordinalValue A ∈ M := hM.sep_mem hK (g.term ordinalValue_injective) (.param hP)
  have hlarge : A ∈ U.filter := (N.mem_iff _ _).1 hz
  let c := const hM hK (w p₀) (hM.transitive hP (ZFSet.mem_range.2 ⟨p₀,rfl⟩))
  let F : InternalFunction M (ordinalValue (K := K)) :=
    ⟨A.piecewise g.1 c.1,InternalFunction.graph_piecewise hM hK ordinalValue_injective hA g c⟩
  have hval : N.val F = N.val g := (N.eq_iff _ _).2 (Filter.mem_of_superset hlarge fun x hx =>
    piecewise_eq_of_mem _ _ _ hx)
  have hall (x : K) : ∃ p : P, w p = F.1 x := by
    by_cases hx : x ∈ A
    · obtain ⟨p,hp⟩ := ZFSet.mem_range.1 hx
      exact ⟨p,hp.trans (piecewise_eq_of_mem A g.1 c.1 hx).symm⟩
    · exact ⟨p₀,(piecewise_eq_of_not_mem A g.1 c.1 hx).symm⟩
  choose f hf using hall
  have he : w ∘ f = F.1 := funext hf
  let F' : InternalFunction M (ordinalValue (K := K)) := ⟨w ∘ f,he.symm ▸ F.2⟩
  refine ⟨f,F'.2,?_⟩
  rw [← N.identity_eq hM hK]
  exact (N.eval_identity ordinalValue_injective F').trans ((congrArg N.val (Subtype.ext he : F' = F)).trans hval)

end Ordinals

end TransitiveUltrapower
end
end Extraction.InternalSets
