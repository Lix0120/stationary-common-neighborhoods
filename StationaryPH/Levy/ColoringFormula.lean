import StationaryPH.Levy.Conditions
import StationaryPH.Forcing.EmbeddingColorValue

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction Extraction.InternalSets
universe u
noncomputable section

/-- An entry of a graph on unordered pairs. -/
def pairEntryF {α : Type} (z a b i : α) : Fml α := exSets fun j p =>
  isUnorderedPair p (j a) (j b) ⊓ isPair (j z) p (j i)

theorem realize_pairEntryF {M : Set ZFSet.{u}} (m : ZFCMinus M) {α : Type} (ρ : α → M) (z a b i : α) :
    (pairEntryF z a b i).Realize ρ ↔ (ρ z).1 = ZFSet.pair ({(ρ a).1,(ρ b).1} : ZFSet) (ρ i).1 := by
  simp only [pairEntryF,realize_exSets,Language.Formula.realize_inf,realize_isUnorderedPair m.transitive,
    realize_isPair m.transitive,extend,Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun ⟨p,h,e⟩ => h ▸ e,fun e => ⟨⟨_,m.pair_mem (ρ a).2 (ρ b).2⟩,rfl,e⟩⟩

def pairColorF {α : Type} (r a b i : α) : Fml α := colorAt.relabel ![r,a,b,i]

@[simp] theorem realize_pairColorF {M : Set ZFSet.{u}} (m : ZFCMinus M) {α : Type} (ρ : α → M) (r a b i : α) :
    (pairColorF r a b i).Realize ρ ↔ ZFSet.pair ({(ρ a).1,(ρ b).1} : ZFSet) (ρ i).1 ∈ (ρ r).1 := by
  rw [pairColorF,Language.Formula.realize_relabel,realize_colorAt m]
  rfl

/-- A graph with domain the two-element subsets of k and values in l. -/
def pairColoringF {α : Type} (r k l : α) : Fml α :=
  functionF r ⊓ (allIn r fun h z => exIn (h k) fun j a => exIn (j (h k)) fun n b =>
    exIn (n (j (h l))) fun o i => (isEq (o (n a)) (o b)).not ⊓ pairEntryF (o (n (j z))) (o (n a)) (o b) i) ⊓
  (allIn k fun h a => allIn (h k) fun j b => (isEq (j a) b).not.imp
    (exIn (j (h l)) fun n i => pairColorF (n (j (h r))) (n (j a)) (n b) i))

def PairColorGraph (r k l : ZFSet.{u}) :=
  (Functional r ∧ ∀ z ∈ r, ∃ a ∈ k, ∃ b ∈ k, ∃ i ∈ l, a ≠ b ∧ z = ZFSet.pair ({a,b} : ZFSet) i) ∧
    ∀ a ∈ k, ∀ b ∈ k, a ≠ b → ∃ i ∈ l, ZFSet.pair ({a,b} : ZFSet) i ∈ r

theorem realize_pairColoringF {M : Set ZFSet.{u}} (m : ZFCMinus M) {α : Type} (ρ : α → M) (r k l : α) :
    (pairColoringF r k l).Realize ρ ↔ PairColorGraph (ρ r).1 (ρ k).1 (ρ l).1 := by
  simp only [pairColoringF,PairColorGraph,Language.Formula.realize_inf,realize_functionF m,realize_allIn m.transitive,
    realize_exIn m.transitive,Language.Formula.realize_imp,Language.Formula.realize_not,realize_isEq,
    realize_pairEntryF m,realize_pairColorF m,exists_prop,extend,Sum.elim_inr,Sum.elim_inl]

private theorem endpoints {K : Type u} {e : Sym2 K} (hne : ¬e.IsDiag) :
    e.out.1 ≠ e.out.2 ∧ Sym2.mk e.out = e := by
  have eq : Sym2.mk e.out = e := e.out_eq
  exact ⟨fun h => hne (eq ▸ Sym2.mk_isDiag_iff.mpr h),eq⟩

/-- The graphs on the two-element subsets of an ordinal with ordinal values are the graphs of pair colorings. -/
theorem pairColorGraph_iff {κ Λ : Cardinal.{u}} (r : ZFSet.{u}) :
    PairColorGraph r (ordinalSet κ) (ordinalSet Λ) ↔
      ∃ c : PairColoring κ.ord.toType Λ.ord.toType, r = Coding.coloringGraphWith (vertex κ) (vertex Λ) c := by
  classical
  let v := vertex κ
  let w := vertex Λ
  let code (e : {e : Sym2 κ.ord.toType // ¬e.IsDiag}) := finCode v (pairEquivFinset _ e).1
  have inj : Function.Injective code := (finCode_injective ordinalValue_injective).comp
    (Subtype.val_injective.comp (pairEquivFinset _).injective)
  have pair (a b : κ.ord.toType) (h : a ≠ b) : code ⟨s(a,b),fun e => h (Sym2.mk_isDiag_iff.mp e)⟩ =
      ({v a,v b} : ZFSet) := by
    dsimp only [code]
    rw [pairEquivFinset_mk,Coding.finCode_pair]
  have ep (e : {e : Sym2 κ.ord.toType // ¬e.IsDiag}) : code e = ({v e.1.out.1,v e.1.out.2} : ZFSet) := by
    obtain ⟨hn,he⟩ := endpoints e.2
    have eq : (⟨s(e.1.out.1,e.1.out.2),fun h => hn (Sym2.mk_isDiag_iff.mp h)⟩ : {e : Sym2 _ // ¬e.IsDiag}) = e :=
      Subtype.ext he
    exact (congrArg code eq).symm.trans (pair _ _ hn)
  constructor
  · rintro ⟨⟨hf,hr⟩,total⟩
    have pick (e : {e : Sym2 κ.ord.toType // ¬e.IsDiag}) : ∃ i : Λ.ord.toType, ZFSet.pair (code e) (w i) ∈ r := by
      obtain ⟨z,hz,he⟩ := total (v e.1.out.1) (ZFSet.mem_range.2 ⟨e.1.out.1,rfl⟩) (v e.1.out.2) (ZFSet.mem_range.2 ⟨e.1.out.2,rfl⟩)
        (fun h => (endpoints e.2).1 (ordinalValue_injective h))
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hz
      exact ⟨i,ep e ▸ he⟩
    choose c hc using pick
    refine ⟨c,ZFSet.ext fun z => ?_⟩
    change z ∈ r ↔ z ∈ graph code (w ∘ c)
    rw [graph,ZFSet.mem_range]
    constructor
    · intro hz
      obtain ⟨a,ha,b,hb,i,hi,hne,rfl⟩ := hr z hz
      obtain ⟨a,rfl⟩ := ZFSet.mem_range.1 ha
      obtain ⟨b,rfl⟩ := ZFSet.mem_range.1 hb
      let e : {e : Sym2 κ.ord.toType // ¬e.IsDiag} := ⟨s(a,b),fun he => hne (congrArg v (Sym2.mk_isDiag_iff.mp he))⟩
      have ecode : code e = ({v a,v b} : ZFSet) := pair a b (fun h => hne (congrArg v h))
      have col := hf _ _ _ (ecode ▸ hz) (hc e)
      exact ⟨e,congrArg₂ ZFSet.pair ecode col.symm⟩
    · rintro ⟨e,rfl⟩; exact hc e
  · rintro ⟨c,rfl⟩
    change PairColorGraph (graph code (w ∘ c)) _ _
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro k x y hx hy
      obtain ⟨e,ek,rfl⟩ := pair_mem_graph.1 hx
      obtain ⟨g,gk,rfl⟩ := pair_mem_graph.1 hy
      rw [inj (ek.trans gk.symm)]
    · intro z hz
      obtain ⟨e,rfl⟩ := ZFSet.mem_range.1 hz
      refine ⟨_,ZFSet.mem_range.2 ⟨e.1.out.1,rfl⟩,_,ZFSet.mem_range.2 ⟨e.1.out.2,rfl⟩,_,ZFSet.mem_range.2 ⟨c e,rfl⟩,
        (fun h => (endpoints e.2).1 (ordinalValue_injective h)),?_⟩
      exact congrArg (fun b => ZFSet.pair b (w (c e))) (ep e)
    · intro a ha b hb hne
      obtain ⟨x,rfl⟩ := ZFSet.mem_range.1 ha
      obtain ⟨y,rfl⟩ := ZFSet.mem_range.1 hb
      let e : {p : Sym2 κ.ord.toType // ¬p.IsDiag} := ⟨s(x,y),fun h => hne (congrArg v (Sym2.mk_isDiag_iff.mp h))⟩
      exact ⟨_,ZFSet.mem_range.2 ⟨c e,rfl⟩,pair_mem_graph.2 ⟨e,pair x y (fun h => hne (congrArg v h)),rfl⟩⟩

end
end Levy
