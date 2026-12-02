import StationaryPH.Iteration.ChosenMaster
import StationaryPH.Forcing.ShortRestrictions

namespace Forcing.Name
open SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {S I : Type u} [Preorder S] [OrderTop S]

def graphSeq (f : ℕ → Name S) : Name S :=
  .mk (ULift.{u} ℕ) (fun n => orderedPair (check (natCode n.down)) (f n.down)) (fun _ => ⊤)

theorem constantTags_congr {a b : I → Name S} {s : S} (h : ∀ i, (a i).ForcesEq (b i) s) :
    (mk I a (fun _ => ⊤)).ForcesEq (mk I b (fun _ => ⊤)) s := by
  constructor <;> intro i t ht _ <;> exact ⟨t,le_rfl,i,le_top,forcesEq_mono ht (h i)⟩

theorem orderedPair_congr {a b x y : Name S} {s : S} (ha : a.ForcesEq x s) (hb : b.ForcesEq y s) :
    (a.orderedPair b).ForcesEq (x.orderedPair y) s := by
  have pair {a b x y : Name S} (h : a.ForcesEq x s) (k : b.ForcesEq y s) :
      (a.unorderedPair b).ForcesEq (x.unorderedPair y) s := by
    apply constantTags_congr; rintro ⟨i⟩; cases i <;> assumption
  exact pair (pair ha ha) (pair ha hb)

end
end Forcing.Name

namespace Forcing.GenericFilterName
open Set Cardinal FirstOrder Extraction Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {P S I : Type u} [Preorder P] [OrderTop P] [Preorder S] [OrderTop S]
variable {M : Set ZFSet.{u}} {w : P → ZFSet.{u}} (g : GenericFilterName M w S) (m : PosetIn M w)

include m

theorem eval_constantTags (a : I → Name P) (b : I → Name S) (s : S) (h : ∀ i, (g.eval (a i)).ForcesEq (b i) s) :
    (g.eval (.mk I a (fun _ => ⊤))).ForcesEq (.mk I b (fun _ => ⊤)) s := by
  constructor
  · intro i t ht _
    exact ⟨t,le_rfl,i.1,le_top,Name.forcesEq_mono ht (h i.1)⟩
  · intro i t ht _
    obtain ⟨u,hu,hm⟩ := g.dense_top m t
    exact ⟨u,hu,⟨i,u,hm⟩,le_rfl,Name.forcesEq_mono (hu.trans ht) (h i)⟩

theorem eval_orderedPair {a b : Name P} {x y : Name S} {s : S} (ha : (g.eval a).ForcesEq x s)
    (hb : (g.eval b).ForcesEq y s) : (g.eval (a.orderedPair b)).ForcesEq (x.orderedPair y) s := by
  have pair {a b : Name P} {x y : Name S} (h : (g.eval a).ForcesEq x s) (k : (g.eval b).ForcesEq y s) :
      (g.eval (a.unorderedPair b)).ForcesEq (x.unorderedPair y) s := by
    apply g.eval_constantTags m; rintro ⟨i⟩; cases i <;> assumption
  exact pair (pair ha ha) (pair ha hb)

theorem graphSeq_code_mem (W : ZFCMinus M) (closed : ClosedOmega M) (a : ℕ → internalNames M w) :
    (Name.graphSeq (fun n => (a n).1)).code w ∈ M := by
  let tag (n : ℕ) := ZFSet.pair ((Name.orderedPair (check (natCode n)) (a n).1).code w) (w ⊤)
  have un {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) : unorderedPairCode (w ⊤) x y ∈ M :=
    W.pair_mem (W.pairCode_mem hx (m.conditions ⊤)) (W.pairCode_mem hy (m.conditions ⊤))
  have ht (n : ℕ) : tag n ∈ M := by
    apply W.pairCode_mem _ (m.conditions ⊤)
    rw [Name.orderedPair_code]
    have nat : natCode.{u} n ∈ M := W.transitive W.infinity (range_natCode_omega ▸ ZFSet.mem_range.2 ⟨n,rfl⟩)
    have hc := W.checkCode_mem w (m.conditions ⊤) nat
    exact un (un hc hc) (un hc (a n).2)
  have h := W.graphRange_mem (closed tag ht)
  rw [graphRange_graph] at h
  have eq : ZFSet.range tag = (Name.graphSeq (fun n => (a n).1)).code w := by
    ext z; change z ∈ ZFSet.range tag ↔ z ∈ ZFSet.range (fun n : ULift.{u} ℕ => tag n.down)
    rw [ZFSet.mem_range,ZFSet.mem_range]
    exact ⟨fun ⟨n,he⟩ => ⟨⟨n⟩,he⟩,fun ⟨n,he⟩ => ⟨n.down,he⟩⟩
  exact eq ▸ h

variable [Small.{u} M]

/-- A countably closed forcing preserves closure of the named extension under external ω-sequences. -/
theorem check_omega_closure (W : ZFCMinus M) (hw : Function.Injective w) (closed : ClosedOmega M)
    (hc : ClosedBelow (ℵ₁ : Cardinal.{u}) (univ : Set S)) (f : ℕ → Name S) (s : S)
    (hf : ∀ n, (f n).ForcesMem g.model s) : (Name.graphSeq f).ForcesMem g.model s := by
  apply Name.forcesMem_of_dense
  intro q hq
  let C (n : ULift.{u} ℕ) := {p : Iic q | ∃ a : internalNames M w, (g.eval a.1).ForcesEq (f n.down) p.1}
  have low (n) : IsLowerSet (C n) := fun _ _ h ⟨a,ha⟩ => ⟨a,Name.forcesEq_mono h ha⟩
  have dense (n) (p : Iic q) : ∃ t ≤ p, t ∈ C n := by
    obtain ⟨t,ht,i,_,he⟩ := hf n.down p.1 (p.2.trans hq)
    refine ⟨⟨t,ht.trans p.2⟩,ht,i.2.choose,Name.forcesEq_symm he⟩
  have card : #(ULift.{u} ℕ) < (ℵ₁ : Cardinal.{u}) := mk_le_aleph0_iff.2 (inferInstance : Countable (ULift.{u} ℕ)) |>.trans_lt aleph0_lt_aleph_one
  obtain ⟨t,_,hs⟩ := Descent.distributive_of_closed (Descent.closedBelow_cone q hc) _ card C low dense ⟨q,le_rfl⟩
  choose a ha using fun n : ℕ => hs ⟨n⟩
  have eq : (g.eval (Name.graphSeq (fun n => (a n).1))).ForcesEq (Name.graphSeq f) t.1 := by
    apply g.eval_constantTags m; intro n; exact g.eval_orderedPair m (g.eval_check m _ _) (ha n.down)
  exact ⟨t.1,t.2,Name.forcesMem_congr eq (Name.forcesEq_refl _ _) (g.mem_model W m hw ⟨_,graphSeq_code_mem m W closed a⟩ _)⟩

end
end Forcing.GenericFilterName
