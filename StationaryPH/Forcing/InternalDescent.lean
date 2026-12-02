import StationaryPH.Forcing.OrdinalRecursion
import StationaryPH.Forcing.SequenceClosure
import StationaryPH.Forcing.AtomicDefinitions

namespace Forcing.SetFormula
open Set Cardinal FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {P : Type u} [Preorder P] {w : P → ZFSet.{u}}
namespace InternalDescent

/-- A condition in the dense set at x which extends the initial condition and every previous value. -/
def Candidate (d o R t x g q : ZFSet.{u}) : Prop :=
  ZFSet.pair x q ∈ R ∧ ZFSet.pair q t ∈ o ∧
    ∀ r ∈ d, ∀ i, ZFSet.pair i r ∈ g → ZFSet.pair q r ∈ o

private def candidateF {α : Type} (d o R t x g q : α) : Fml α :=
  hasEdge R x q ⊓ (hasEdge o q t ⊓ allIn d fun l r => allSets fun j i =>
    (hasEdge (j (l g)) i (j r)).imp (hasEdge (j (l o)) (j (l q)) (j r)))

private theorem realize_candidateF {α : Type} (h : Transitive V) (ρ : α → V) (d o R t x g q : α) :
    (candidateF d o R t x g q).Realize ρ ↔ Candidate (ρ d).1 (ρ o).1 (ρ R).1 (ρ t).1 (ρ x).1 (ρ g).1 (ρ q).1 := by
  simp only [candidateF,Candidate,Language.Formula.realize_inf,realize_allIn h,realize_allSets,
    Language.Formula.realize_imp,realize_hasEdge h,extend,Sum.elim_inl,Sum.elim_inr]
  apply and_congr_right; intro _; apply and_congr_right; intro _
  exact ⟨fun H r hr i hi => H r hr ⟨i,(coordinates_mem h (ρ g).2 hi).1⟩ hi,fun H r hr i => H r hr i.1⟩

private def before (k E z q : ZFSet.{u}) := ∃ ξ ∈ k, ZFSet.pair ξ q ∈ E ∧ ∃ η ∈ ξ, ZFSet.pair η z ∈ E
private def beforeF {α : Type} (k E z q : α) : Fml α :=
  exIn k fun l ξ => hasEdge (l E) ξ (l q) ⊓ exIn ξ fun j η => hasEdge (j (l E)) η (j (l z))

private theorem realize_beforeF {α : Type} (h : Transitive V) (ρ : α → V) (k E z q : α) :
    (beforeF k E z q).Realize ρ ↔ before (ρ k).1 (ρ E).1 (ρ z).1 (ρ q).1 := by
  simp only [before,beforeF,realize_exIn h,Language.Formula.realize_inf,realize_hasEdge h,extend,
    Sum.elim_inl,Sum.elim_inr,exists_prop]

private def firstF {α : Type} (d o R t k E x g q : α) : Fml α :=
  (isMem q d ⊓ (candidateF d o R t x g q ⊓
    allIn d fun l z => (beforeF (l k) (l E) z (l q)).imp (candidateF (l d) (l o) (l R) (l t) (l x) (l g) z).not)) ⊔
    ((isEq q t) ⊓ allIn d fun l z => (candidateF (l d) (l o) (l R) (l t) (l x) (l g) z).not)

private theorem realize_firstF {α : Type} (h : Transitive V) (ρ : α → V) (d o R t k E x g q : α) :
    (firstF d o R t k E x g q).Realize ρ ↔
      let C := Candidate (ρ d).1 (ρ o).1 (ρ R).1 (ρ t).1 (ρ x).1 (ρ g).1
      ((ρ q).1 ∈ (ρ d).1 ∧ C (ρ q).1 ∧ ∀ z ∈ (ρ d).1, before (ρ k).1 (ρ E).1 z (ρ q).1 → ¬ C z) ∨
        ((ρ q).1 = (ρ t).1 ∧ ∀ z ∈ (ρ d).1, ¬ C z) := by
  simp only [firstF,Language.Formula.realize_sup,Language.Formula.realize_inf,realize_isMem,realize_isEq,
    realize_candidateF h,realize_allIn h,Language.Formula.realize_imp,realize_beforeF h,Language.Formula.realize_not,
    extend,Sum.elim_inl,Sum.elim_inr]

/-- The first possible condition in a well-order of P in V, with initial condition t as default. -/
theorem chooseStep (v : ZFCMinus V) (m : PosetIn V w) (hw : Function.Injective w) (R : V) (t : P) :
    ∃ f : ZFSet.{u} → ZFSet.{u} → P, Nonempty (DefinableOperation V (fun x g => w (f x g))) ∧
      ∀ x g, (∃ q, Candidate (ZFSet.range w) (orderCode w) R.1 (w t) x g (w q)) →
        Candidate (ZFSet.range w) (orderCode w) R.1 (w t) x g (w (f x g)) := by
  classical
  let d : V := ⟨ZFSet.range w,m.carrier⟩
  obtain ⟨o,ho,e,he⟩ := v.wellOrder d
  let E := graph (fun ξ : o.1.toSet => ξ.1) (fun ξ => (e ξ).1)
  let rank (q : P) : o.1.toSet := e.symm ⟨w q,ZFSet.mem_range.2 ⟨q,rfl⟩⟩
  have inj : Function.Injective rank := fun a b h => hw (congrArg Subtype.val (e.symm.injective h))
  let lt (q p : P) := (rank q).1 ∈ (rank p).1
  have wf : WellFounded lt := InvImage.wf (fun q => (rank q).1) ZFSet.mem_wf
  have earlier (p q : P) : before o.1 E (w p) (w q) ↔ lt p q := by
    have val (q : P) : (e (rank q)).val = w q := by simp [rank]
    constructor
    · rintro ⟨ξ,_,hq,η,hη,hp⟩
      obtain ⟨b,rfl,hb⟩ := pair_mem_graph.1 hq
      obtain ⟨a,rfl,ha⟩ := pair_mem_graph.1 hp
      have eq {i : o.1.toSet} {p : P} (h : (e i).1 = w p) : i = rank p :=
        e.injective (Subtype.ext (h.trans (val p).symm))
      change (rank p).1 ∈ (rank q).1
      rwa [← eq ha,← eq hb]
    · intro hpq
      exact ⟨_,(rank q).2,pair_mem_graph.2 ⟨rank q,rfl,val q⟩,_,hpq,pair_mem_graph.2 ⟨rank p,rfl,val p⟩⟩
  let C (x g : ZFSet.{u}) := {p : P | Candidate d.1 (orderCode w) R.1 (w t) x g (w p)}
  let f (x g : ZFSet.{u}) := if h : (C x g).Nonempty then (wf.has_min _ h).choose else t
  have minSpec {x g : ZFSet.{u}} (h : (C x g).Nonempty) :
      f x g ∈ C x g ∧ ∀ p ∈ C x g, ¬ lt p (f x g) := by
    simpa only [f,dif_pos h] using (wf.has_min _ h).choose_spec
  let params : Fin 6 → V := ![d,⟨orderCode w,m.order⟩,R,⟨w t,m.conditions t⟩,o,⟨E,he⟩]
  let par (i : Fin 6) : Unit ⊕ (Unit ⊕ (Unit ⊕ Fin 6)) := .inr (.inr (.inr i))
  refine ⟨f,⟨⟨Fin 6,params,firstF (par 0) (par 1) (par 2) (par 3) (par 4) (par 5)
    (.inl ()) (.inr (.inl ())) (.inr (.inr (.inl ()))),?_,fun _ _ => m.conditions _⟩⟩,fun _ _ h => (minSpec h).1⟩
  intro x g y
  rw [realize_firstF v.transitive]
  change ((y.1 ∈ d.1 ∧ Candidate d.1 _ _ _ x.1 g.1 y.1 ∧
    ∀ z ∈ d.1, before o.1 E z y.1 → ¬ Candidate d.1 _ _ _ x.1 g.1 z) ∨
    (y.1 = w t ∧ ∀ z ∈ d.1, ¬ Candidate d.1 _ _ _ x.1 g.1 z)) ↔ y.1 = w (f x.1 g.1)
  by_cases h : (C x.1 g.1).Nonempty
  · obtain ⟨hf,hm⟩ := minSpec h
    constructor
    · rintro (⟨hy,hc,hmin⟩|⟨_,hn⟩)
      · obtain ⟨q,hq⟩ := ZFSet.mem_range.1 hy
        have hqC : q ∈ C x.1 g.1 := by change Candidate _ _ _ _ _ _ (w q); rwa [hq]
        rcases ZFSet.IsOrdinal.mem_trichotomous (ho.mem (rank q).2) (ho.mem (rank (f x.1 g.1)).2) with hl|he|hl
        · exact (hm q hqC hl).elim
        · exact hq.symm.trans (congrArg w (inj (Subtype.ext he)))
        · exact (hmin _ (ZFSet.mem_range.2 ⟨_,rfl⟩) (hq ▸ (earlier _ _).2 hl) hf).elim
      · exact (hn _ (ZFSet.mem_range.2 ⟨_,rfl⟩) hf).elim
    · rintro he
      refine Or.inl ⟨he.symm ▸ ZFSet.mem_range.2 ⟨_,rfl⟩,he.symm ▸ hf,?_⟩
      rintro z hz hlt hC
      obtain ⟨q,rfl⟩ := ZFSet.mem_range.1 hz
      exact hm q hC ((earlier _ _).1 (he ▸ hlt))
  · have hn : ∀ z ∈ d.1, ¬ Candidate d.1 (orderCode w) R.1 (w t) x.1 g.1 z := by
      rintro z hz hC; obtain ⟨q,rfl⟩ := ZFSet.mem_range.1 hz; exact h ⟨q,hC⟩
    rw [show f x.1 g.1 = t from dif_neg h]
    exact ⟨fun H => H.elim (fun ⟨hy,hc,_⟩ => (hn _ hy hc).elim) And.left,fun he => Or.inr ⟨he,hn⟩⟩

end InternalDescent
end
end Forcing.SetFormula
