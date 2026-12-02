import StationaryPH.Forcing.OrdinalRecursion
import StationaryPH.Forcing.SeedComplete
import StationaryPH.Forcing.ModelChoice

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
open scoped Classical
variable {V : Set ZFSet.{u}}

theorem range_natCode_omega : ZFSet.range natCode.{u} = ZFSet.omega := by
  apply ZFSet.ext; intro z; rw [ZFSet.mem_range]
  constructor
  · rintro ⟨n,rfl⟩
    induction n with | zero => exact ZFSet.omega_zero | succ n ih => exact ZFSet.omega_succ ih
  · induction z using Quotient.inductionOn with | _ b =>
      rintro ⟨⟨n⟩,hn⟩; exact ⟨n,(ZFSet.sound hn).symm⟩

private theorem pred_nat (n : ℕ) : ZFSet.sUnion (natCode.{u} (n+1)) = natCode n := by
  have trans (n : ℕ) : (natCode.{u} n).IsTransitive := by
    induction n with
    | zero => exact fun _ hz => (ZFSet.not_mem_empty _ hz).elim
    | succ n ih =>
      intro z hz x hx
      rw [Coding.natCode_succ] at hz ⊢
      rcases ZFSet.mem_insert_iff.1 hz with rfl|hz
      · exact ZFSet.mem_insert_of_mem _ hx
      · exact ZFSet.mem_insert_of_mem _ (ih z hz hx)
  apply ZFSet.ext; intro z; rw [ZFSet.mem_sUnion]
  constructor
  · rintro ⟨b,h,hz⟩
    rw [Coding.natCode_succ] at h
    rcases ZFSet.mem_insert_iff.1 h with rfl|h; exact hz; exact trans n b h hz
  · intro h; exact ⟨natCode n,by rw [Coding.natCode_succ]; exact ZFSet.mem_insert _ _,h⟩

private def iterateStep (start F : ZFSet.{u}) (n g : ZFSet.{u}) :=
  if n = ∅ then start else valueAt F (valueAt g (ZFSet.sUnion n))

private def iterateOp (v : ZFCMinus V) (start F : V) : DefinableOperation V (iterateStep start.1 F.1) where
  Param := Fin 3
  params := ![⟨∅,v.empty_mem⟩,start,F]
  formula :=
    let x : Unit ⊕ (Unit ⊕ (Unit ⊕ Fin 3)) := .inl ()
    let g := Sum.inr (Sum.inl ())
    let y := Sum.inr (Sum.inr (Sum.inl ()))
    let par := fun i : Fin 3 => Sum.inr (Sum.inr (Sum.inr i))
    (isEq x (par 0) ⊓ isEq y (par 1)) ⊔ ((isEq x (par 0)).not ⊓ exSets fun j t =>
      (sUnionOperation v).formula t (j x) (j x) ⊓ exSets fun k a => isValue a (k (j g)) (k t) ⊓ isValue (k (j y)) (k (j (par 2))) a)
  realizes := by
    intro x g y
    simp only [Language.Formula.realize_sup,Language.Formula.realize_inf,Language.Formula.realize_not,realize_isEq,
      realize_exSets,(sUnionOperation v).realize,realize_isValue v.transitive,extend,Sum.elim_inl,Sum.elim_inr]
    change ((x.1 = ∅ ∧ y.1 = start.1) ∨ (x.1 ≠ ∅ ∧ ∃ t : V, t.1 = ZFSet.sUnion x.1 ∧
      ∃ a : V, a.1 = valueAt g.1 t.1 ∧ y.1 = valueAt F.1 a.1)) ↔ _
    by_cases h : x.1 = ∅
    · simp [h,iterateStep]
    · rw [show iterateStep start.1 F.1 x.1 g.1 = _ from if_neg h]
      constructor
      · rintro (⟨hx,_⟩|⟨_,t,ht,a,ha,hy⟩)
        · exact (h hx).elim
        · rwa [ha,ht] at hy
      · exact fun he => Or.inr ⟨h,⟨_,v.union_mem x.2⟩,rfl,
          ⟨_,valueAt_mem_model v.separationReplacement g.2 (v.union_mem x.2)⟩,rfl,he⟩
  closed := fun {x g} hx hg => by
    unfold iterateStep; split; exact start.2
    exact valueAt_mem_model v.separationReplacement F.2 (valueAt_mem_model v.separationReplacement hg (v.union_mem hx))

/-- The graph of iteration of a material function on ω is in V. -/
theorem ZFCMinus.iteration_mem (v : ZFCMinus V) (start F : V) (f : ℕ → ZFSet.{u}) (h₀ : f 0 = start.1)
    (hs : ∀ n, f (n+1) = valueAt F.1 (f n)) : graph natCode f ∈ V := by
  let step := iterateStep start.1 F.1
  let tr := DefinableOperation.recursionGraph step
  have e (n : ℕ) : step (natCode n) (tr (natCode n)) = f n := by
    induction n with
    | zero => exact (show step (natCode 0) _ = start.1 from if_pos rfl).trans h₀.symm
    | succ n ih =>
      have hm : natCode.{u} n ∈ natCode (n+1) := by rw [Coding.natCode_succ]; exact ZFSet.mem_insert _ _
      have hn : natCode.{u} (n+1) ≠ ∅ := fun h => ZFSet.not_mem_empty _ (h ▸ hm)
      rw [show step (natCode (n+1)) _ = _ from if_neg hn,pred_nat,hs]
      apply congrArg (valueAt F.1)
      rw [show tr (natCode (n+1)) = _ from DefinableOperation.recursionGraph_eq step _]
      exact (valueAt_graph (f := fun x : (natCode.{u} (n+1)).toSet => step x.1 (tr x.1)) Subtype.val_injective
        (⟨natCode n,hm⟩ : (natCode.{u} (n+1)).toSet)).trans ih
  have eq : tr ZFSet.omega = graph natCode f := by
    rw [show tr ZFSet.omega = _ from DefinableOperation.recursionGraph_eq step _]
    apply ZFSet.ext; intro z; rw [graph,graph,ZFSet.mem_range,ZFSet.mem_range]
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨n,hn⟩ := ZFSet.mem_range.1 (show x.1 ∈ ZFSet.range natCode.{u} from range_natCode_omega.symm ▸ x.2)
      exact ⟨n,by change ZFSet.pair _ _ = ZFSet.pair x.1 (step x.1 (tr x.1)); rw [←hn,e]⟩
    · rintro ⟨n,rfl⟩
      exact ⟨⟨natCode n,show natCode.{u} n ∈ ZFSet.omega from by rw [← range_natCode_omega]; exact ZFSet.mem_range.2 ⟨n,rfl⟩⟩,congrArg _ (e n)⟩
  exact eq ▸ (iterateOp v start F).recursionGraph_mem v v.infinity

private theorem accessible_of_partial {d r g : ZFSet.{u}} (hg : PartialCollapse d r g) (y : ZFSet.{u}) :
    ∀ a : d.toSet, ZFSet.pair a.1 y ∈ g → Acc (fun a b : d.toSet => ZFSet.pair a.1 b.1 ∈ r) a := by
  induction y using ZFSet.inductionOn with
  | h y ih =>
    intro a ha; constructor; intro b hb
    obtain ⟨z,hz,he⟩ := (hg a.1 a.2 y ha).2 b.1 b.2 hb
    exact ih z hz b he

/-- If a material relation fails to be well founded, V contains a descending ω-sequence. -/
theorem ZFCMinus.wellFounded_of_no_internal_descent (v : ZFCMinus V) (d r : V)
    (noBranch : ∀ f : ℕ → d.1.toSet, graph natCode (fun n => (f n).1) ∈ V →
      ¬∀ n, ZFSet.pair (f (n+1)).1 (f n).1 ∈ r.1) :
    WellFounded (fun a b : d.1.toSet => ZFSet.pair a.1 b.1 ∈ r.1) := by
  classical
  let good (x : ZFSet.{u}) := ∃ g : V, PartialCollapse d.1 r.1 g.1 ∧ ∃ y, ZFSet.pair x y ∈ g.1
  let bad := d.1.sep (fun x => ¬ good x)
  have hbad : bad ∈ V := by
    let φ : Fml (Unit ⊕ Bool) := (exSets fun j g =>
      isPartialCollapse (j (.inr false)) (j (.inr true)) g ⊓ hasLabel g (j (.inl ()))).not
    apply v.toSeparation.sep_mem v.transitive φ (Bool.rec d r) d.2
    intro x _
    simp only [φ,Language.Formula.realize_not,realize_exSets,Language.Formula.realize_inf,
      realize_isPartialCollapse v.transitive,realize_hasLabel v.transitive,extend,Sum.elim_inl,Sum.elim_inr]; rfl
  have pred (a : V) (ha : a.1 ∈ bad) : ∃ b : V, b.1 ∈ bad ∧ ZFSet.pair b.1 a.1 ∈ r.1 := by
    obtain ⟨hd,hn⟩ := ZFSet.mem_sep.1 ha
    by_contra! H
    apply hn; apply partialCollapse_step v.toZFMinus d r a.1 hd
    intro b hb hba; by_contra hg
    exact H ⟨b,v.transitive d.2 hb⟩ (ZFSet.mem_sep.2 ⟨hb,hg⟩) hba
  constructor; intro a
  by_cases h : good a.1
  · obtain ⟨g,hg,y,he⟩ := h; exact accessible_of_partial hg y a he
  let φ := isMem (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr false)) ⊓
    hasEdge (Sum.inr (Sum.inr true)) (Sum.inr (Sum.inl ())) (Sum.inl ())
  let params : Bool → V := Bool.rec (⟨bad,hbad⟩ : V) r
  obtain ⟨s,hs,ht⟩ := v.uniformize φ params ⟨bad,hbad⟩ (by
    intro x hx
    obtain ⟨y,hy,hr⟩ := pred x hx
    exact ⟨y,Language.Formula.realize_inf.2 ⟨(realize_isMem _ _ _).2 hy,(realize_hasEdge v.transitive _ _ _ _).2 hr⟩⟩)
  have valid (x : bad.toSet) : (s x).1 ∈ bad ∧ ZFSet.pair (s x).1 x.1 ∈ r.1 :=
    ⟨(realize_isMem _ _ _).1 (Language.Formula.realize_inf.1 (ht x)).1,
      (realize_hasEdge v.transitive _ _ _ _).1 (Language.Formula.realize_inf.1 (ht x)).2⟩
  let start : bad.toSet := ⟨a.1,ZFSet.mem_sep.2 ⟨a.2,h⟩⟩
  let next (x : bad.toSet) : bad.toSet := ⟨(s x).1,(valid x).1⟩
  let path (n : ℕ) := next^[n] start
  have suc (n : ℕ) : path (n+1) = next (path n) := Function.iterate_succ_apply' next n start
  let f (n : ℕ) : d.1.toSet := ⟨(path n).1,(ZFSet.mem_sep.1 (path n).2).1⟩
  have hf := v.iteration_mem ⟨a.1,v.transitive d.2 a.2⟩ ⟨_,hs⟩ (fun n => (f n).1) rfl (by
    intro n; change (path (n+1)).1 = valueAt (graph Subtype.val (fun x => (s x).1)) (path n).1
    rw [suc]; exact (valueAt_graph (f := fun x => (s x).1) Subtype.val_injective (path n)).symm)
  exact (noBranch f hf (fun n => by change ZFSet.pair (path (n+1)).1 (path n).1 ∈ r.1; rw [suc]; exact (valid _).2)).elim

end
end Forcing.SetFormula
