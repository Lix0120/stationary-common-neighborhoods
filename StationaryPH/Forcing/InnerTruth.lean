import StationaryPH.Forcing.InnerAll
import StationaryPH.Forcing.RelativeFormula

namespace Forcing.ForcedEmbedding
open Set FirstOrder Cardinal SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {P Q : Type u} [Preorder P] [Preorder Q] [OrderTop Q] {W : Set ZFSet.{u}} {κ : Cardinal.{u}} {H : Name Q}
variable {w : P → ZFSet.{u}} {α : Type} [Finite α] {n : ℕ}
variable {j : ForcedEmbedding W κ Q ⊤} {m : PosetIn W w}

theorem local_atom {k : ℕ} (g : j.GenericName (j.innerCarrier m) H) (hw : Function.Injective w)
    (ord : ∀ p q, w q ⊆ w p ↔ p ≤ q) (φ : setLanguage.BoundedFormula α n) (χ : Fml (Fin k))
    (v : Fin k → α ⊕ Fin n) (a : α → j.T) (b : Fin n → j.T) (q : Q)
    (valid : ∀ i, j.InnerName (j.innerCarrier m) (Sum.elim a b i) q)
    (ground : ∀ (f : α ⊕ Fin n → internalNames W w) (p : P), Forces _ φ (f ∘ Sum.inl) (f ∘ Sum.inr) p ↔ Forces _ χ (f ∘ v) Fin.elim0 p) :
    j.locallyInner m H φ a b q ↔ j.locallyInner m H χ ((Sum.elim a b) ∘ v) Fin.elim0 q := by
  let A := InnerAssertion.full φ
  let B : InnerAssertion (α ⊕ Fin n) := ⟨Fin k,0,χ,v,Fin.elim0⟩
  have src (f : α ⊕ Fin n → internalNames W w) (p : P) : A.Realized f p ↔ B.Realized f p := by
    change _ ↔ Forces _ χ _ (f ∘ Fin.elim0) p
    rw [Subsingleton.elim (f ∘ (Fin.elim0 : Fin 0 → α ⊕ Fin n)) Fin.elim0]; apply ground
  have h := (show A.Local j m H (Sum.elim a b) q ↔ B.Local j m H (Sum.elim a b) q from
    ⟨g.rule_one hw ord A B (fun f p => (src f p).1) valid,g.rule_one hw ord B A (fun f p => (src f p).2) valid⟩)
  change _ ↔ j.locallyInner m H χ _ ((Sum.elim a b) ∘ Fin.elim0) q at h
  rw [Subsingleton.elim ((Sum.elim a b) ∘ (Fin.elim0 : Fin 0 → α ⊕ Fin n)) Fin.elim0] at h
  exact h

/-- The forcing theorem for the valuation of names in the target of a forced elementary embedding. -/
theorem GenericName.inner_truth (g : j.GenericName (j.innerCarrier m) H) (hw : Function.Injective w)
    (ord : ∀ p q, w q ⊆ w p ↔ p ≤ q) (atomic : j.AtomicInnerTruth m H)
    (φ : setLanguage.BoundedFormula α n) (a : α → j.T) (b : Fin n → j.T) (q : Q)
    (valid : ∀ i, j.InnerName (j.innerCarrier m) (Sum.elim a b i) q) :
    ForcesIn (j.innerModel (j.innerCarrier m) H) φ (fun i => Name.valuation H (a i).1) (fun i => Name.valuation H (b i).1) q ↔
      j.locallyInner m H φ a b q := by
  let D := j.innerModel (j.innerCarrier m) H
  let val (x : j.T) := Name.valuation H x.1
  have term (t : setLanguage.Term (α ⊕ Fin n)) :
      Sum.elim (val ∘ a) (val ∘ b) (varOf t) = val (Sum.elim a b (varOf t)) := by rcases varOf t with i|i <;> rfl
  have atomTerm (f : α ⊕ Fin n → internalNames W w) (v : setLanguage.Term (α ⊕ Fin n)) :
      nameOf (f ∘ Sum.inl) (f ∘ Sum.inr) v = (f (varOf v)).1 := by unfold nameOf; rcases varOf v with i|i <;> rfl
  induction φ generalizing q with
  | falsum => exact ⟨False.elim,not_locallyInner_falsum a b q⟩
  | equal s t =>
    let v := ![varOf s,varOf t]
    let χ := isEq (0 : Fin 2) 1
    have L := local_atom g hw ord (.equal s t) χ v a b q valid (fun f p => by
      change Name.ForcesEq (nameOf _ _ s) (nameOf _ _ t) p ↔ Name.ForcesEq (f (varOf s)).1 (f (varOf t)).1 p
      rw [atomTerm,atomTerm])
    have eq : (Sum.elim a b) ∘ v = ![Sum.elim a b (varOf s),Sum.elim a b (varOf t)] := by funext i; fin_cases i <;> rfl
    rw [eq] at L
    change Name.ForcesEq (Sum.elim (val ∘ a) (val ∘ b) _) (Sum.elim (val ∘ a) (val ∘ b) _) q ↔ _
    rw [term,term]
    exact (atomic.eq _ _ q (valid _) (valid _)).trans L.symm
  | rel R ts =>
    cases R
    let v := ![varOf (ts 0),varOf (ts 1)]
    let χ := isMem (0 : Fin 2) 1
    have L := local_atom g hw ord (.rel .mem ts) χ v a b q valid (fun f p => by
      change Name.ForcesMem (nameOf _ _ (ts 0)) (nameOf _ _ (ts 1)) p ↔ Name.ForcesMem (f (varOf (ts 0))).1 (f (varOf (ts 1))).1 p
      rw [atomTerm,atomTerm])
    have eq : (Sum.elim a b) ∘ v = ![Sum.elim a b (varOf (ts 0)),Sum.elim a b (varOf (ts 1))] := by funext i; fin_cases i <;> rfl
    rw [eq] at L
    change Name.ForcesMem (Sum.elim (val ∘ a) (val ∘ b) _) (Sum.elim (val ∘ a) (val ∘ b) _) q ↔ _
    rw [term,term]
    exact (atomic.mem _ _ q (valid _) (valid _)).trans L.symm
  | imp φ ψ ih jh =>
    rw [g.locallyInner_imp hw ord φ ψ a b q valid]
    apply forall_congr'; intro r; apply forall_congr'; intro hr
    have v (i) := forces_mono _ _ _ _ hr (valid i)
    exact imp_congr (ih b r v term atomTerm) (jh b r v term atomTerm)
  | @all n φ ih =>
    rw [g.locallyInner_all hw ord φ a b q valid]
    have eval (z : j.T) : (val ∘ Fin.snoc b z) = Fin.snoc (val ∘ b) (val z) := Fin.comp_snoc val b z
    have go (r : Q) (hr : r ≤ q) (z : j.T) (hz : j.InnerName (j.innerCarrier m) z r) :
        ForcesIn D φ (val ∘ a) (Fin.snoc (val ∘ b) (val z)) r ↔ j.locallyInner m H φ a (Fin.snoc b z) r := by
      have vv : ∀ i, j.InnerName (j.innerCarrier m) (Sum.elim a (Fin.snoc b z) i) r := by
        rintro (i|i)
        · exact forces_mono _ _ _ _ hr (valid (.inl i))
        · exact Fin.lastCases (by simpa using hz) (fun k => by simpa using forces_mono _ _ _ _ hr (valid (.inr k))) i
      rw [←eval]
      apply ih _ r vv
      · intro v; rcases varOf v with i|i <;> rfl
      · intro f v; unfold nameOf; rcases varOf v with i|i <;> rfl
    constructor
    · intro H₀ r hr z hz
      exact (go r hr z hz).1 (H₀ r hr _ (j.inner_mem (j.innerCarrier m) H z le_top hz))
    · intro H₀ r hr x hx
      apply forcesIn_of_dense D φ
      intro t ht
      obtain ⟨v,hv,z,hz,he⟩ := j.inner_local (j.innerCarrier m) H x hx t ht
      have vq := hv.trans (ht.trans hr)
      have f := (go v vq z hz).2 (H₀ v vq z hz)
      refine ⟨v,hv,(forcesIn_congr D φ _ _ (Fin.snoc (val ∘ b) (val z)) (Fin.snoc (val ∘ b) x) v (fun _ => Name.forcesEq_refl _ _) ?_).1 f⟩
      intro i
      exact Fin.lastCases (by simpa using Name.forcesEq_symm he) (fun k => by simp; apply Name.forcesEq_refl) i

end
end Forcing.ForcedEmbedding
