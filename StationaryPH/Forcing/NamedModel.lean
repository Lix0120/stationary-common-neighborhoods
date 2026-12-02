import StationaryPH.Forcing.ForcedEmbedding

namespace Forcing.SetFormula
open Set FirstOrder FirstOrder.Language
universe u
noncomputable section
variable {Q : Type u} [Preorder Q] {α : Type}

/-- Under p a name for a member of D extends each local name below q ≤ p. -/
theorem extend_local_name (D : Name Q) (p q : Q) (b : modelNames D p) (x : Name Q) (hx : x.ForcesMem D q) :
    ∃ y : modelNames D p, y.1.ForcesEq x q := by
  classical
  let E : Set Q := {s : Q | s ≤ q ∨ ¬ ∃ t, t ≤ s ∧ t ≤ q}
  have hd (s : Q) : ∃ t ≤ s, t ∈ E := by
    by_cases h : ∃ t, t ≤ s ∧ t ≤ q
    · obtain ⟨t,ht,htq⟩ := h; exact ⟨t,ht,Or.inl htq⟩
    · exact ⟨s,le_rfl,Or.inr h⟩
  obtain ⟨A,hA,han,hpred⟩ := exists_predense_antichain E hd
  let f (a : A) := if a.val ≤ q then x else b.1
  let y := Name.mix A f
  have he : y.ForcesEq x q := by
    apply Name.forcesEq_of_dense; intro r hr
    obtain ⟨a,ha,s,hs,hsa⟩ := hpred r
    have haq : a ≤ q := (hA ha).resolve_right (fun h => h ⟨s,hsa,hs.trans hr⟩)
    have h := Name.forcesEq_mono hsa (Name.forcesEq_mix han f ⟨a,ha⟩)
    exact ⟨s,hs,by simpa only [f,if_pos haq] using h⟩
  refine ⟨⟨y,?_⟩,he⟩
  apply Name.forcesMem_of_dense; intro r hr
  obtain ⟨a,ha,s,hs,hsa⟩ := hpred r
  have h := Name.forcesEq_symm (Name.forcesEq_mono hsa (Name.forcesEq_mix han f ⟨a,ha⟩))
  refine ⟨s,hs,Name.forcesMem_congr h (Name.forcesEq_refl _ _) ?_⟩
  by_cases haq : a ≤ q
  · simpa only [f,if_pos haq] using Name.forcesMem_mono (hsa.trans haq) hx
  · simpa only [f,if_neg haq] using Name.forcesMem_mono (hs.trans hr) b.2

private abbrev termName {n : ℕ} (a : α → Name Q) (b : Fin n → Name Q) (v : setLanguage.Term (α ⊕ Fin n)) :=
  Sum.elim a b (varOf v)

/-- Forcing truth in a named model D. The universal quantifier ranges over all names
which a stronger condition forces to be in D. -/
def ForcesIn (D : Name Q) : ∀ {n}, setLanguage.BoundedFormula α n → (α → Name Q) → (Fin n → Name Q) → Q → Prop
  | _,.falsum,_,_,_ => False
  | _,.equal s t,a,b,p => (termName a b s).ForcesEq (termName a b t) p
  | _,.rel .mem t,a,b,p => (termName a b (t 0)).ForcesMem (termName a b (t 1)) p
  | _,.imp φ ψ,a,b,p => ∀ q ≤ p, ForcesIn D φ a b q → ForcesIn D ψ a b q
  | _,.all φ,a,b,p => ∀ q ≤ p, ∀ x : Name Q, x.ForcesMem D q → ForcesIn D φ a (Fin.snoc b x) q

theorem forces_modelNames_iff (D : Name Q) {p : Q} (z : modelNames D p) {n : ℕ} (φ : setLanguage.BoundedFormula α n)
    (a : α → modelNames D p) (b : Fin n → modelNames D p) (v : α → Name Q) (t : Fin n → Name Q)
    {q : Q} (hq : q ≤ p) (ha : ∀ i, (a i).1.ForcesEq (v i) q) (hb : ∀ i, (b i).1.ForcesEq (t i) q) :
    Forces (modelNames D p) φ a b q ↔ ForcesIn D φ v t q := by
  have term (s : setLanguage.Term (α ⊕ Fin n)) : (nameOf a b s).ForcesEq (termName v t s) q := by
    unfold nameOf termName; rcases varOf s with i|i; exact ha i; exact hb i
  induction φ generalizing q with
  | falsum => rfl
  | equal s w => exact ⟨fun h => Name.forcesEq_trans (Name.forcesEq_symm (term s)) (Name.forcesEq_trans h (term w)),
      fun h => Name.forcesEq_trans (term s) (Name.forcesEq_trans h (Name.forcesEq_symm (term w)))⟩
  | rel R x => cases R; exact ⟨Name.forcesMem_congr (term (x 0)) (term (x 1)),
      Name.forcesMem_congr (Name.forcesEq_symm (term (x 0))) (Name.forcesEq_symm (term (x 1)))⟩
  | imp φ ψ ih jh =>
    apply forall_congr'; intro r; apply forall_congr'; intro hr
    exact imp_congr (ih b t (hr.trans hq) (fun i => Name.forcesEq_mono hr (ha i)) (fun i => Name.forcesEq_mono hr (hb i))
      (fun s => Name.forcesEq_mono hr (term s))) (jh b t (hr.trans hq) (fun i => Name.forcesEq_mono hr (ha i))
      (fun i => Name.forcesEq_mono hr (hb i)) (fun s => Name.forcesEq_mono hr (term s)))
  | @all n φ ih =>
    have go {r : Q} (hr : r ≤ q) (c : modelNames D p) (x : Name Q) (hc : c.1.ForcesEq x r) :=
      let h₁ (i : α) := Name.forcesEq_mono hr (ha i)
      let h₂ (i : Fin (n+1)) : ((Fin.snoc b c : Fin (n+1) → modelNames D p) i).1.ForcesEq ((Fin.snoc t x : Fin (n+1) → Name Q) i) r :=
        Fin.lastCases (by simpa using hc) (fun j => by simpa only [Fin.snoc_castSucc] using Name.forcesEq_mono hr (hb j)) i
      ih (Fin.snoc b c) (Fin.snoc t x) (hr.trans hq) h₁ h₂ (fun s => by
        unfold nameOf termName; rcases varOf s with i|i; exact h₁ i; exact h₂ i)
    constructor
    · intro H r hr x hx
      obtain ⟨c,hc⟩ := extend_local_name D p r z x hx
      exact (go hr c x hc).1 (forces_mono _ φ _ _ hr (H c))
    · intro H c
      exact (go le_rfl c c.1 (Name.forcesEq_refl _ _)).2 (H q le_rfl c.1 (Name.forcesMem_mono hq c.2))

end
end Forcing.SetFormula

namespace Forcing.ForcedEmbedding
open Set Cardinal FirstOrder Extraction Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {κ : Cardinal.{u}} {W : Set ZFSet.{u}} {Q : Type u} [Preorder Q] [OrderTop Q] {p : Q}

/-- Elementarity for the universal forcing clause over arbitrary local names. -/
theorem elementaryIn (j : ForcedEmbedding W κ Q p) {n : ℕ} (φ : Fml (Fin n)) (a : Fin n → W) (h : φ.Realize a) :
    ForcesIn j.target φ (fun i => (j.image (a i)).1) Fin.elim0 p :=
  (forces_modelNames_iff j.target j.seed φ (j.image ∘ a) Fin.elim0 _ Fin.elim0 le_rfl
    (fun _ => Name.forcesEq_refl _ _) (fun i => i.elim0)).1 (j.elementary φ a h)

def ofRelative (W₀ : ZFCMinus W) (hk : kappaSet κ ∈ W) (D : Name Q)
    (hD : ∀ a b : Name Q, ∀ q ≤ p, a.ForcesMem D q → b.ForcesMem a q → b.ForcesMem D q)
    (j : W → modelNames D p)
    (he : ∀ {n : ℕ} (φ : Fml (Fin n)) (a : Fin n → W), φ.Realize a → ForcesIn D φ (fun i => (j (a i)).1) Fin.elim0 p)
    (hfix : ∀ i (hi : vertex κ i ∈ W), (j ⟨_,hi⟩).1.ForcesEq (check (vertex κ i)) p)
    (hmove : (check (kappaSet κ)).ForcesMem (j ⟨_,hk⟩).1 p) : ForcedEmbedding W κ Q p where
  source := W₀
  kappa_mem := hk
  target := D
  transitive := hD
  image := j
  fixed := hfix
  moved := hmove
  elementary φ a H := (forces_modelNames_iff D (j ⟨_,hk⟩) φ (j ∘ a) Fin.elim0 _ Fin.elim0 le_rfl
    (fun _ => Name.forcesEq_refl _ _) (fun i => i.elim0)).2 (he φ a H)

/-- For a set-sized W the family of image names gives a single name for the graph of j. -/
def name [Small.{u} W] (j : ForcedEmbedding W κ Q p) : Name Q :=
  .mk (Shrink.{u} W) (fun i => let a := (equivShrink W).symm i; Name.orderedPair (check a.1) (j.image a).1) (fun _ => ⊤)

theorem name_val [Small.{u} W] (j : ForcedEmbedding W κ Q p) (H : Set Q) (hH : ⊤ ∈ H) :
    j.name.val H = graph (fun a : W => a.1) (fun a => (j.image a).1.val H) := by
  apply ZFSet.ext; intro y
  change y ∈ ZFSet.range _ ↔ y ∈ ZFSet.range _
  rw [ZFSet.mem_range,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨i,_⟩,rfl⟩
    refine ⟨(equivShrink W).symm i,?_⟩
    let a := (equivShrink W).symm i
    change ZFSet.pair a.1 ((j.image a).1.val H) = (Name.orderedPair (check a.1) (j.image a).1).val H
    rw [Name.val_orderedPair _ _ hH,val_check hH]
  · rintro ⟨a,rfl⟩
    refine ⟨⟨equivShrink W a,hH⟩,?_⟩
    simp only [Equiv.symm_apply_apply,Name.val_orderedPair _ _ hH,val_check hH]

end
end Forcing.ForcedEmbedding
