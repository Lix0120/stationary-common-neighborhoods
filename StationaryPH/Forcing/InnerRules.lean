import StationaryPH.Forcing.InnerPredicates
import StationaryPH.Forcing.InnerDense

namespace Forcing.ForcedEmbedding
open Set FirstOrder Cardinal SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {P Q : Type u} [Preorder P] [Preorder Q] [OrderTop Q] {W : Set ZFSet.{u}} {κ : Cardinal.{u}}
variable {w : P → ZFSet.{u}} {ι I : Type}

structure InnerAssertion (ι : Type) where
  vars : Type
  n : ℕ
  formula : setLanguage.BoundedFormula vars n
  free : vars → ι
  bound : Fin n → ι

namespace InnerAssertion
variable (A : InnerAssertion ι)

def Realized (a : ι → internalNames W w) (p : P) : Prop :=
  Forces (internalNames W w) A.formula (a ∘ A.free) (a ∘ A.bound) p

def HoldsAt (j : ForcedEmbedding W κ Q ⊤) (m : PosetIn W w) (a : ι → j.T) (p : j.T) (s : Q) : Prop :=
  j.innerForces m A.formula (a ∘ A.free) (a ∘ A.bound) p s

def expression {α : Type} (v : ι → α) (d o x : α) : Fml α := forcingAt A.formula (v ∘ A.free) (v ∘ A.bound) d o x

theorem realize_expression {α : Type} (m : PosetIn W w) (W₀ : ZFCMinus W) (hw : Function.Injective w)
    (v : ι → α) (d o x : α) (ρ : α → W) (hd : (ρ d).1 = ZFSet.range w) (ho : (ρ o).1 = orderCode w)
    (p : P) (hp : (ρ x).1 = w p) (a : ι → internalNames W w) (ha : ∀ i, (ρ (v i)).1 = (a i).1.code w) :
    (A.expression v d o x).Realize ρ ↔ A.Realized a p :=
  realize_forcingAt m hw W₀ _ _ _ d o x ρ hd ho _ _ p (fun i => ha (A.free i)) (fun i => ha (A.bound i)) hp

theorem holds_expression {α : Type} (j : ForcedEmbedding W κ Q ⊤) (m : PosetIn W w)
    (v : ι → α) (d o x : α) (ρ : α → j.T) (hd : ρ d = j.innerCarrier m) (ho : ρ o = j.innerOrder m) (q : Q) :
    Holds j.T (A.expression v d o x) ρ q ↔ A.HoldsAt j m (ρ ∘ v) (ρ x) q :=
  holds_forcingAt j m _ _ _ d o x ρ hd ho q

end InnerAssertion

/-- Transfer of an inference between forcing statements at two comparable conditions. -/
theorem inner_rule [Finite ι] [Finite I] (j : ForcedEmbedding W κ Q ⊤) (m : PosetIn W w) (hw : Function.Injective w)
    (ord : ∀ p q, w q ⊆ w p ↔ p ≤ q)
    (G : I → InnerAssertion ι) (loc : I → Bool) (goal : InnerAssertion ι)
    (src : ∀ (f : ι → internalNames W w) (p q : P), q ≤ p →
      (∀ i, (G i).Realized f (if loc i then q else p)) → goal.Realized f q)
    (a : ι → j.T) (s : Q) (valid : ∀ i, j.InnerName (j.innerCarrier m) (a i) s)
    (x y : j.T) (hx : x.1.ForcesMem (j.innerCarrier m).1 s) (hy : y.1.ForcesMem (j.innerCarrier m).1 s)
    (hxy : x.1.ForcesSubset y.1 s) (h : ∀ i, (G i).HoldsAt j m a (if loc i then y else x) s) : goal.HoldsAt j m a y s := by
  let α := TransferVars ι Bool
  let d : α := .inl 0
  let o : α := .inl 1
  let l : ι → α := Sum.inr ∘ Sum.inl
  let c : Bool → α := Sum.inr ∘ Sum.inr
  let pre := finiteConj (fun i => (G i).expression l d o (c (loc i)))
  let F := (isMem (c false) d).imp ((isMem (c true) d).imp ((isSubset (c false) (c true)).imp (pre.imp (goal.expression l d o (c true)))))
  have source (f : ι → internalNames W w) (b : Bool → W) : F.Realize (sourceArgs m f b) := by
    let ρ := sourceArgs m f b
    intro mem₁ mem₂ sub hpre
    obtain ⟨p,hp⟩ := ZFSet.mem_range.1 ((realize_isMem ρ _ _).1 mem₁)
    obtain ⟨q,hq⟩ := ZFSet.mem_range.1 ((realize_isMem ρ _ _).1 mem₂)
    have le := (realize_isSubset j.source.transitive ρ _ _).1 sub
    apply (goal.realize_expression m j.source hw l d o (c true) ρ rfl rfl q hq.symm f (fun _ => rfl)).2
    apply src f p q ((ord q p).1 (hp ▸ hq ▸ le))
    intro i
    have hi := (realize_finiteConj ρ _).1 hpre i
    have eq : (ρ (c (loc i))).1 = w (if loc i then q else p) := by cases v : loc i <;> simp only [Bool.false_eq_true,↓reduceIte]; exacts [hp.symm,hq.symm]
    exact ((G i).realize_expression m j.source hw l d o _ ρ rfl rfl _ eq f (fun _ => rfl)).1 hi
  let b : Bool → j.T := Bool.rec x y
  let ρ := j.targetArgs m a b
  have sub := (j.holds_subset ρ le_top (c false) (c true)).2 hxy
  have preH : Holds j.T pre ρ s := by
    apply (holds_finiteConj ..).2
    intro i
    apply ((G i).holds_expression j m l d o _ ρ rfl rfl s).2
    have eq : ρ (c (loc i)) = (if loc i then y else x) := by cases h : loc i <;> rfl
    rw [eq]
    exact h i
  have H := (j.transfer_names m F source a b s valid) s le_rfl hx s le_rfl hy s le_rfl sub s le_rfl preH
  exact (goal.holds_expression j m l d o (c true) ρ rfl rfl s).1 H

end
end Forcing.ForcedEmbedding
