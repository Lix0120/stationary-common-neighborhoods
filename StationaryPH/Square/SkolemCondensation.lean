import StationaryPH.Square.SkolemParameters
import StationaryPH.Square.SigmaCondensation
import StationaryPH.Square.JensenHull

namespace Square.Jensen
open Set Function
universe u
noncomputable section
namespace Skolem
open Hull (collapse mem_collapse)

def collapsedPredicate (S A : Set ZFSet.{u}) : Set ZFSet.{u} :=
  {z | ∃ x : S, x.1 ∈ A ∧ collapse S x.1 = z}

namespace WitnessClosed
variable {S A : Set ZFSet.{u}} {α : Ordinal.{u}} (sub : S ⊆ (level α).toSet) (hc : WitnessClosed A S α)
include sub hc

theorem extensional (x y : S) (h : ∀ z : S, z.1 ∈ x.1 ↔ z.1 ∈ y.1) : x = y := by
  have incl (x y : S) (h : ∀ z : S, z.1 ∈ x.1 → z.1 ∈ y.1) : x.1 ⊆ y.1 := by
    intro z hz
    by_contra hn
    let φ : PredicateDelta (Option (Fin 2)) := .pure ((Delta.mem none (some 0)).conj (.neg (.mem none (some 1))))
    have w : ∃ z : (level α).toSet, φ.eval A (env (fun i => (![x,y] i).1) z.1) :=
      ⟨⟨z,level_transitive α _ (sub x.2) hz⟩,hz,hn⟩
    obtain ⟨s,hs,ht⟩ := hc φ ![x,y] w
    exact ht (h s hs)
  exact Subtype.ext (ZFSet.ext fun z => ⟨fun hz => incl x y (fun s => (h s).1) hz,
    fun hz => incl y x (fun s => (h s).2) hz⟩)

private theorem collapse_mem_iff (x y : S) : collapse S x.1 ∈ collapse S y.1 ↔ x.1 ∈ y.1 := by
  rw [mem_collapse]; refine ⟨?_,fun h => ⟨x.1,h,x.2,rfl⟩⟩
  rintro ⟨b,hb,hS,eq⟩
  have e : (⟨b,hS⟩ : S) = x := Hull.collapse_injective S (extensional sub hc) eq
  exact congrArg Subtype.val e ▸ hb

theorem bounded_pure {ι : Type} [Fintype ι] (φ : Delta ι) (v : ι → S) :
    φ.eval (fun i => collapse S (v i).1) ↔ φ.eval (fun i => (v i).1) := by
  revert v
  revert ‹Fintype ι›
  induction φ with
  | mem i j =>
    intro inst v
    exact collapse_mem_iff sub hc _ _
  | neg φ ih =>
    intro inst v
    exact not_congr (ih _)
  | conj φ ψ ih jh =>
    intro inst v
    exact and_congr (ih _) (jh _)
  | all i φ ih =>
    intro inst v
   
    let V (x : S) : Option _ → S := fun j => j.elim x v
    have E (x : S) : φ.eval (env (fun j => collapse S (v j).1) (collapse S x.1)) ↔ φ.eval (env (fun j => (v j).1) x.1) := by
      have h := ih (V x)
      have ec : (fun j => collapse S ((V x) j).1) = env (fun j => collapse S (v j).1) (collapse S x.1) := by funext j; cases j <;> rfl
      have ev : (fun j => ((V x) j).1) = env (fun j => (v j).1) x.1 := by funext j; cases j <;> rfl
      rwa [ec,ev] at h
    constructor
    · intro H z hz
      by_contra hn
      let ψ : PredicateDelta (Option _) := .pure ((Delta.mem none (some i)).conj φ.neg)
      have ex : ∃ y : (level α).toSet, ψ.eval A (env (fun j => (v j).1) y.1) :=
        ⟨⟨z,level_transitive α _ (sub (v i).2) hz⟩,hz,hn⟩
      obtain ⟨x,hx,hno⟩ := hc ψ v ex
      exact hno ((E x).1 (H _ ((collapse_mem_iff sub hc _ _).2 hx)))
    · intro H z hz
      obtain ⟨x,hx,hs,rfl⟩ := (mem_collapse S).1 hz
      exact (E ⟨x,hs⟩).2 (H _ hx)

theorem bounded {ι : Type} [Fintype ι] (φ : PredicateDelta ι) (v : ι → S) :
    φ.eval (collapsedPredicate S A) (fun i => collapse S (v i).1) ↔ φ.eval A (fun i => (v i).1) := by
  revert v
  revert ‹Fintype ι›
  induction φ with
  | pure φ =>
    intro inst v
    exact bounded_pure sub hc φ v
  | atom i =>
    intro inst v
   
    refine ⟨?_,fun h => ⟨v i,h,rfl⟩⟩
    rintro ⟨x,hx,e⟩
    change (v i).1 ∈ A
    have ex : x = v i := Hull.collapse_injective S (extensional sub hc) e
    exact ex ▸ hx
  | neg φ ih =>
    intro inst v
    exact not_congr (ih _)
  | conj φ ψ ih jh =>
    intro inst v
    exact and_congr (ih _) (jh _)
  | all i φ ih =>
    intro inst v
   
    let V (x : S) : Option _ → S := fun j => j.elim x v
    have E (x : S) : φ.eval (collapsedPredicate S A) (env (fun j => collapse S (v j).1) (collapse S x.1)) ↔ φ.eval A (env (fun j => (v j).1) x.1) := by
      have h := ih (V x)
      have ec : (fun j => collapse S ((V x) j).1) = env (fun j => collapse S (v j).1) (collapse S x.1) := by funext j; cases j <;> rfl
      have ev : (fun j => ((V x) j).1) = env (fun j => (v j).1) x.1 := by funext j; cases j <;> rfl
      rwa [ec,ev] at h
    constructor
    · intro H z hz
      by_contra hn
      let ψ := (PredicateDelta.pure (Delta.mem none (some i))).conj φ.neg
      have ex : ∃ y : (level α).toSet, ψ.eval A (env (fun j => (v j).1) y.1) :=
        ⟨⟨z,level_transitive α _ (sub (v i).2) hz⟩,hz,hn⟩
      obtain ⟨x,hx,hno⟩ := hc ψ v ex
      exact hno ((E x).1 (H _ ((collapse_mem_iff sub hc _ _).2 hx)))
    · intro H z hz
      obtain ⟨x,hx,hs,rfl⟩ := (mem_collapse S).1 hz
      exact (E ⟨x,hs⟩).2 (H _ hx)

/-- Σ₁ condensation for a substructure of (Jα,A). The inverse collapse has
range S and preserves and reflects Σ₁ formulas with the predicate. -/
theorem condensation : ∃ β : Ordinal.{u}, ∃ j : (level β).toSet → (level α).toSet,
    (Set.range (fun z => (j z).1) = S) ∧
    (∀ x : S, ∃ t : (level β).toSet, t.1 = collapse S x.1 ∧ (j t).1 = x.1) ∧
    ∀ {ι : Type} [Fintype ι] (φ : PredicateDelta (Option ι)) (v : ι → (level β).toSet),
      (∃ y : (level α).toSet, φ.eval A (env (fun i => (j (v i)).1) y.1)) ↔
        ∃ y : (level β).toSet, φ.eval (collapsedPredicate S A) (env (fun i => (v i).1) y.1) := by
  let inc (x : S) : (level α).toSet := ⟨x.1,sub x.2⟩
  letI : Small.{u} S := small_of_injective (show Injective inc from fun _ _ eq => Subtype.ext (congrArg (fun z : (level α).toSet => z.1) eq))
  let M := Hull.model S
  let e := Hull.iso S (extensional sub hc)
  let j (z : M.toSet) := inc (e.symm z)
  have hm {ι : Type} [Fintype ι] (φ : PredicateDelta (Option ι)) (v : ι → M.toSet) :
      (∃ y : (level α).toSet, φ.eval A (env (fun i => (j (v i)).1) y.1)) ↔
        ∃ y : M.toSet, φ.eval (collapsedPredicate S A) (env (fun i => (v i).1) y.1) := by
    let w (i) := e.symm (v i)
    have eq (y : S) : φ.eval (collapsedPredicate S A) (env (fun i => (v i).1) (e y).1) ↔
        φ.eval A (env (fun i => (w i).1) y.1) := by
      let f (i : Option _) := i.elim y w
      have E := bounded sub hc φ f
      have ev : (fun i => (f i).1) = env (fun i => (w i).1) y.1 := by funext i; cases i <;> rfl
      have ec : (fun i => collapse S (f i).1) = env (fun i => (v i).1) (e y).1 := by
        funext i
        cases i with
        | none => rfl
        | some i => exact congrArg Subtype.val (e.apply_symm_apply (v i))
      rwa [ec,ev] at E
    constructor
    · intro H
      obtain ⟨y,hy⟩ := hc φ w H
      exact ⟨e y,(eq y).2 hy⟩
    · rintro ⟨y,hy⟩
      exact ⟨j y,(eq (e.symm y)).1 ((e.apply_symm_apply y).symm ▸ hy)⟩
  have elementary : SigmaOneElementary j := fun φ v => hm (.pure φ) v
  obtain ⟨β,hβ⟩ := SigmaOneElementary.condensation (Hull.model_transitive S) elementary
  suffices orig : ∃ k : M.toSet → (level α).toSet, Set.range (fun x => (k x).1) = S ∧
      (∀ x : S, ∃ t : M.toSet, t.1 = collapse S x.1 ∧ (k t).1 = x.1) ∧
      ∀ {ι : Type} [Fintype ι] (φ : PredicateDelta (Option ι)) (v : ι → M.toSet),
        (∃ y : (level α).toSet, φ.eval A (env (fun i => (k (v i)).1) y.1)) ↔
          ∃ y : M.toSet, φ.eval (collapsedPredicate S A) (env (fun i => (v i).1) y.1) by
    exact ⟨β,hβ ▸ orig⟩
  refine ⟨j,Set.ext fun x => ⟨fun ⟨t,ht⟩ => ht ▸ (e.symm t).2,fun hs => ⟨e ⟨x,hs⟩,congrArg Subtype.val (e.symm_apply_apply _)⟩⟩,
    fun x => ⟨e x,rfl,congrArg Subtype.val (e.symm_apply_apply x)⟩,@hm⟩

end WitnessClosed
end Skolem
end
end Square.Jensen
