import StationaryPH.Forcing.NamedModel

namespace Forcing.SetFormula
open Set FirstOrder
universe u
noncomputable section
variable {Q : Type u} [Preorder Q] [OrderTop Q] {D : Name Q} {p : Q} {α β : Type}


def TransitiveName (D : Name Q) (p : Q) :=
  ∀ a b : Name Q, ∀ q ≤ p, a.ForcesMem D q → b.ForcesMem a q → b.ForcesMem D q

/-- Bounded formulas with checked parameters are absolute for a transitive named model. -/
def CheckAbsolute (D : Name Q) (p : Q) (φ : Fml α) : Prop :=
  ∀ (ρ : α → modelNames D p) (v : α → (univ : Set ZFSet.{u})) (q : Q), q ≤ p →
    (∀ i, (ρ i).1.ForcesEq (check (v i).1) q) → (Holds (modelNames D p) φ ρ q ↔ φ.Realize v)

namespace CheckAbsolute

theorem mem (a b : α) : CheckAbsolute D p (isMem a b) := by
  intro ρ v q _ hv
  exact (Iff.intro (Name.forcesMem_congr (hv a) (hv b))
    (Name.forcesMem_congr (Name.forcesEq_symm (hv a)) (Name.forcesEq_symm (hv b)))).trans
      ((Name.forcesMem_check_iff _ _ _).trans (realize_isMem v a b).symm)

theorem eq (a b : α) : CheckAbsolute D p (isEq a b) := by
  intro ρ v q _ hv
  apply Iff.trans _ ((Name.forcesEq_check_iff (v a).1 (v b).1 q).trans (realize_isEq v a b).symm)
  exact ⟨fun h => Name.forcesEq_trans (Name.forcesEq_symm (hv a)) (Name.forcesEq_trans h (hv b)),
    fun h => Name.forcesEq_trans (hv a) (Name.forcesEq_trans h (Name.forcesEq_symm (hv b)))⟩

theorem bot : CheckAbsolute D p (⊥ : Fml α) := fun _ _ _ _ _ => Iff.rfl

theorem imp {φ ψ : Fml α} (h : CheckAbsolute D p φ) (k : CheckAbsolute D p ψ) :
    CheckAbsolute D p (φ.imp ψ) := by
  intro ρ v q hq hv
  rw [Language.Formula.realize_imp]
  constructor
  · intro H hφ
    exact (k _ _ _ hq hv).1 (H q le_rfl ((h _ _ _ hq hv).2 hφ))
  · intro H s hs hφ
    have e := fun i => Name.forcesEq_mono hs (hv i)
    exact (k _ _ _ (hs.trans hq) e).2 (H ((h _ _ _ (hs.trans hq) e).1 hφ))

theorem not {φ : Fml α} (h : CheckAbsolute D p φ) : CheckAbsolute D p φ.not := h.imp bot
theorem inf {φ ψ : Fml α} (h : CheckAbsolute D p φ) (k : CheckAbsolute D p ψ) :
    CheckAbsolute D p (φ ⊓ ψ) := (h.imp k.not).not
theorem sup {φ ψ : Fml α} (h : CheckAbsolute D p φ) (k : CheckAbsolute D p ψ) :
    CheckAbsolute D p (φ ⊔ ψ) := h.not.imp k

private theorem args_checked {ρ : α → modelNames D p} {v : α → (univ : Set ZFSet.{u})} {q : Q}
    (e : ∀ i, (ρ i).1.ForcesEq (check (v i).1) q) {t : modelNames D p} {x : (univ : Set ZFSet.{u})}
    (h : t.1.ForcesEq (check x.1) q) (i : α ⊕ Unit) :
    (addArg ρ t i).1.ForcesEq (check (extend v x i).1) q := by
  rcases i with i|⟨⟩
  · exact e i
  · exact h

theorem allIn_checked (tr : TransitiveName D p) (b : α) (B : Body α)
    (h : CheckAbsolute D p (B Sum.inl (.inr ()))) : CheckAbsolute D p (allIn b B) := by
  intro ρ v q hq hv
  rw [realize_allIn (fun _ _ => trivial : Transitive (univ : Set ZFSet.{u}))]
  change Holds _ (allSets _) _ _ ↔ _
  rw [holds_allSets]
  constructor
  · intro H x hx
    have hm := (Name.forcesMem_check_iff x (v b).1 q).2 hx
    have hm' := Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_symm (hv b)) hm
    obtain ⟨t,ht⟩ := extend_local_name D p q (ρ b) (check x)
      (tr _ _ q hq (Name.forcesMem_mono hq (ρ b).2) hm')
    have hh := H t q le_rfl (Name.forcesMem_congr (Name.forcesEq_symm ht) (Name.forcesEq_refl _ _) hm')
    exact (h _ _ _ hq (args_checked hv (x := ⟨x,trivial⟩) ht)).1 hh
  · intro H t r hr hm
    apply forces_of_dense
    intro s hs
    have hm' := Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_mono hr (hv b)) hm
    obtain ⟨k,hk,x,hx,ht⟩ := Name.dense_check_eq hm' s hs
    have htq := hk.trans (hs.trans hr)
    exact ⟨k,hk,(h _ _ _ (htq.trans hq) (args_checked (fun i => Name.forcesEq_mono htq (hv i))
      (x := ⟨x,trivial⟩) ht)).2 (H x hx)⟩

theorem exIn_checked (tr : TransitiveName D p) (b : α) (B : Body α)
    (h : CheckAbsolute D p (B Sum.inl (.inr ()))) : CheckAbsolute D p (exIn b B) :=
  (allIn_checked tr b _ h.not).not

theorem singleton (tr : TransitiveName D p) (s a : α) : CheckAbsolute D p (isSingleton s a) :=
  (mem _ _).inf (allIn_checked tr _ _ (eq _ _))

theorem unorderedPair (tr : TransitiveName D p) (s a b : α) : CheckAbsolute D p (isUnorderedPair s a b) :=
  ((mem _ _).inf (mem _ _)).inf (allIn_checked tr _ _ ((eq _ _).sup (eq _ _)))

theorem pair (tr : TransitiveName D p) (s a b : α) : CheckAbsolute D p (isPair s a b) :=
  exIn_checked tr _ _ ((singleton tr _ _).inf
    (exIn_checked tr _ _ ((unorderedPair tr _ _ _).inf (unorderedPair tr _ _ _))))

end CheckAbsolute
end
end Forcing.SetFormula
