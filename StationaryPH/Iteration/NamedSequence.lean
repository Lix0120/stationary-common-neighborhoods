import StationaryPH.Iteration.NamedPairs

namespace Forcing.ForcedEmbedding
open Set Cardinal FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {κ : Cardinal.{u}} {W : Set ZFSet.{u}} {S : Type u} [Preorder S] [OrderTop S] {p : S}
variable (j : ForcedEmbedding W κ S p) {q : S} {α : Type} [Finite α]

theorem holds_edge (ρ : α → j.T) (hq : q ≤ p) (g a b : α) :
    Holds j.T (hasEdge g a b) ρ q ↔ ((ρ a).1.orderedPair (ρ b).1).ForcesMem (ρ g).1 q := by
  rw [hasEdge,holds_exIn]
  constructor
  · intro H; apply Name.forcesMem_of_dense; intro t ht
    obtain ⟨u,hu,x,hx,hp⟩ := H t ht
    have eq := (j.holds_opair (addArg ρ x) (hu.trans (ht.trans hq)) (.inr ()) (.inl a) (.inl b)).1 hp
    exact ⟨u,hu,Name.forcesMem_congr eq (Name.forcesEq_refl _ _) hx⟩
  · intro h t ht
    have hm := Name.forcesMem_mono ht h
    obtain ⟨x,he⟩ := j.local_member (ht.trans hq) (Name.forcesMem_mono (ht.trans hq) (ρ g).2) hm
    exact ⟨t,le_rfl,x,Name.forcesMem_congr (Name.forcesEq_symm he) (Name.forcesEq_refl _ _) hm,
      (j.holds_opair (addArg ρ x) (ht.trans hq) (.inr ()) (.inl a) (.inl b)).2 he⟩

theorem components_eq (z a b c d : j.T) (hq : q ≤ p) (h : z.1.ForcesEq (a.1.orderedPair b.1) q)
    (k : z.1.ForcesEq (c.1.orderedPair d.1) q) : a.1.ForcesEq c.1 q ∧ b.1.ForcesEq d.1 q := by
  let φ : Fml (Fin 5) := (isPair 0 1 2 ⊓ isPair 0 3 4).imp (isEq 1 3 ⊓ isEq 2 4)
  let ρ : Fin 5 → j.T := ![z,a,b,c,d]
  have H := j.universal_finite φ (fun v => by
    rw [Language.Formula.realize_imp,Language.Formula.realize_inf,Language.Formula.realize_inf,
      realize_isPair j.source.transitive,realize_isPair j.source.transitive,realize_isEq,realize_isEq]
    intro ⟨l,r⟩; exact ZFSet.pair_inj.1 (l.symm.trans r)) ρ
  exact (holds_inf ..).1 (H q hq ((holds_inf ..).2 ⟨(j.holds_opair ρ hq 0 1 2).2 h,(j.holds_opair ρ hq 0 3 4).2 k⟩))

/-- Every row of the named sequence has the prescribed value at its natural-number index. -/
theorem sequence_edge (ρ : α → j.T) (hq : q ≤ p) (g n x : α) (f : ℕ → j.T) (i : ℕ)
    (N : ℕ → j.T) (nat : ∀ k, (N k).1.ForcesEq (check (natCode k)) q)
    (eq : (ρ g).1.ForcesEq (Name.graphSeq (fun k => (f k).1)) q) (e : (ρ n).1.ForcesEq (check (natCode i)) q) :
    Holds j.T (hasEdge g n x) ρ q ↔ (ρ x).1.ForcesEq (f i).1 q := by
  rw [j.holds_edge ρ hq g n x]
  let ab := (ρ n).1.orderedPair (ρ x).1
  constructor
  · intro hm; apply Name.forcesEq_of_dense; intro t ht
    have mem := Name.forcesMem_congr (Name.forcesEq_refl _ _) eq hm
    obtain ⟨u,hu,k,_,he⟩ := mem t ht
    obtain ⟨z,hz⟩ := j.local_member (hu.trans (ht.trans hq)) (Name.forcesMem_mono (hu.trans (ht.trans hq)) (ρ g).2) (Name.forcesMem_mono (hu.trans ht) hm)
    have eqp := Name.forcesEq_trans (Name.forcesEq_trans hz he)
      (Name.orderedPair_congr (Name.forcesEq_symm (Name.forcesEq_mono (hu.trans ht) (nat k.down))) (Name.forcesEq_refl _ _))
    obtain ⟨h₁,h₂⟩ := j.components_eq z (ρ n) (ρ x) (N k.down) (f k.down) (hu.trans (ht.trans hq)) hz eqp
    have hh := Name.forcesEq_trans (Name.forcesEq_symm (Name.forcesEq_mono (hu.trans ht) e))
      (Name.forcesEq_trans h₁ (Name.forcesEq_mono (hu.trans ht) (nat k.down)))
    have hi := Coding.natCode_injective ((Name.forcesEq_check_iff _ _ _).1 hh)
    exact ⟨u,hu,hi.symm ▸ h₂⟩
  · intro hx
    have hm : ((check (natCode i)).orderedPair (f i).1).ForcesMem (Name.graphSeq (fun k => (f k).1)) q :=
      fun t _ => ⟨t,le_rfl,⟨i⟩,le_top,Name.forcesEq_refl _ _⟩
    exact Name.forcesMem_congr (Name.forcesEq_symm (Name.orderedPair_congr e hx)) (Name.forcesEq_symm eq) hm

end
end Forcing.ForcedEmbedding
