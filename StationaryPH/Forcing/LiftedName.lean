import StationaryPH.Forcing.EmbeddingColorValue
import StationaryPH.Forcing.ShortRestrictions
import StationaryPH.Forcing.NamedModel

namespace Forcing
open Set Cardinal FirstOrder Extraction Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {κ Λ : Cardinal.{u}} {W : Set ZFSet.{u}} {Q : Type u} [Preorder Q] [OrderTop Q]

/-- The existential forcing clause for an elementary embedding with critical point κ. -/
def ForcesCriticalEmbedding (Q : Type u) [Preorder Q] [OrderTop Q] (W : Set ZFSet.{u}) (κ : Cardinal.{u}) : Prop :=
  ∀ p : Q, ∃ q ≤ p, Nonempty (ForcedEmbedding W κ Q q)

theorem constraints_mem (W₀ : ZFCMinus W) (hκ : kappaSet κ ∈ W) (hΛ : Λ < κ)
    (hW : ClosedSequences W (Order.succ Λ)) (c : PairColoring κ.ord.toType Λ.ord.toType)
    (hc : Coding.coloringGraphWith (vertex κ) (vertex Λ) c ∈ W)
    (t : Set (κ.ord.toType × Λ.ord.toType)) (ht : #t ≤ Λ) : subsetCode (vertex κ) (Descent.constraints c t) ∈ W := by
  let δ := (#t).ord
  have hδ : δ < (Order.succ Λ).ord := Cardinal.ord_lt_ord.2 (Order.lt_succ_iff.2 ht)
  obtain ⟨e⟩ : Nonempty (δ.toType ≃ t) := Cardinal.eq.mp (mk_ord_toType _)
  let B := subsets W₀.separationReplacement hκ
  let f (a : t) := (internalColorRow W₀ hκ hΛ c hc a.val.1 a.val.2)ᶜ
  have hg := hW δ hδ (fun i => subsetCode (vertex κ) (f (e i)).1) (fun i => (f (e i)).2)
  let a : B := ⟨_,W₀.separationReplacement.toSetOperations.iUnion_mem hg⟩
  have he : (aᶜ).val = Descent.constraints c t := by
    ext x
    change (¬ x ∈ ⋃ i, (f (e i)).1) ↔ ∀ b ∈ t, x ∈ neighbors c b.2 b.1
    rw [mem_iUnion]; push_neg
    exact ⟨fun h b hb => by simpa [f] using h (e.symm ⟨b,hb⟩),fun h i hn => hn (h _ (e i).2)⟩
  rw [← he]; exact (aᶜ).prop

/-- Lemma 3.5. A single mixed name for the function α ↦ j(c)(α,κ), with (2.1). -/
theorem exists_lifted_color_function (hinf : ℵ₀ ≤ Λ) (hΛ : Λ < κ) (hW : ClosedSequences W (Order.succ Λ))
    (emb : W ↪ₑ[setLanguage] {x | HasHereditarySizeLE κ x}) (inc : ∀ a, (emb a).1 = a.1)
    (hforce : ForcesCriticalEmbedding Q W κ) (c : PairColoring κ.ord.toType Λ.ord.toType)
    (hc : Coding.coloringGraphWith (vertex κ) (vertex Λ) c ∈ W) :
    ∃ f : Name Q, Name.ForcesSubset f (check (subsetCode (Descent.entry (κ := κ) (Λ := Λ)) univ)) ⊤ ∧ Descent.TotalOn f ⊤ κ Λ ∧
      (∀ (q : Q) (x : κ.ord.toType) (i k : Λ.ord.toType), Descent.assigned f q x i → Descent.assigned f q x k → i = k) ∧ Descent.StationaryRestrictions c f := by
  let D := {p : Q | Nonempty (ForcedEmbedding W κ Q p)}
  obtain ⟨B,hB,han,hpred⟩ := exists_predense_antichain D hforce
  let j (a : B) := Classical.choice (hB a.prop)
  let g (a : B) := (j a).colorName hΛ c hc
  let f := Name.mix B g
  have eqs (a : B) := Name.forcesEq_mix han g a
  have hu : ℵ₀ ≤ κ := hinf.trans hΛ.le
  have hne := Ordinal.toType_nonempty_iff_ne_zero.2 (mt Cardinal.ord_eq_zero.1 (aleph0_pos.trans_le hu).ne')
  refine ⟨f,?_,?_,?_,?_⟩
  · intro z q _ hz
    apply Name.forcesMem_of_dense; intro s hs
    obtain ⟨a,ha,r,hrs,hra⟩ := hpred s
    let b : B := ⟨a,ha⟩
    have hr := Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_mono hra (eqs b)) (Name.forcesMem_mono (hrs.trans hs) hz)
    exact ⟨r,hrs,Descent.nameOfValues_subset ((j b).colorValue hΛ c hc) r z r le_rfl hr⟩
  · intro q _ x
    obtain ⟨a,ha,r,hr,hra⟩ := hpred q
    let b : B := ⟨a,ha⟩
    obtain ⟨s,hs,i,hi⟩ := (j b).total hΛ c hc hu hW r hra x
    exact ⟨s,hs.trans hr,i,Name.forcesMem_congr (Name.forcesEq_refl _ _)
      (Name.forcesEq_symm (Name.forcesEq_mono (hs.trans hra) (eqs b))) hi⟩
  · intro q x i k hi hk
    obtain ⟨a,ha,r,hr,hra⟩ := hpred q
    let b : B := ⟨a,ha⟩
    have h := Name.forcesEq_mono hra (eqs b)
    exact (j b).unique hΛ c hc hra x i k
      (Name.forcesMem_congr (Name.forcesEq_refl _ _) h (Name.forcesMem_mono hr hi))
      (Name.forcesMem_congr (Name.forcesEq_refl _ _) h (Name.forcesMem_mono hr hk))
  · intro q t ht H
    obtain ⟨a,ha,r,hr,hra⟩ := hpred q
    let b : B := ⟨a,ha⟩
    have hr' := (j b).restrictions hΛ c hc hW hne r hra t ht (fun z s hs hsz =>
      Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_mono (hs.trans hra) (eqs b)) (H z s (hs.trans hr) hsz))
    exact stationary_of_elementary_hereditary (j b).source.transitive hu emb inc (j b).kappa_mem
      (constraints_mem (j b).source (j b).kappa_mem hΛ hW c hc t ht) hr'

theorem exists_lifted_color_name (hinf : ℵ₀ ≤ Λ) (hΛ : Λ < κ) (hW : ClosedSequences W (Order.succ Λ))
    (emb : W ↪ₑ[setLanguage] {x | HasHereditarySizeLE κ x}) (inc : ∀ a, (emb a).1 = a.1)
    (hforce : ForcesCriticalEmbedding Q W κ) (c : PairColoring κ.ord.toType Λ.ord.toType)
    (hc : Coding.coloringGraphWith (vertex κ) (vertex Λ) c ∈ W) :
    ∃ f : Name Q, Descent.TotalOn f ⊤ κ Λ ∧
      (∀ (q : Q) (x : κ.ord.toType) (i k : Λ.ord.toType), Descent.assigned f q x i → Descent.assigned f q x k → i = k) ∧ Descent.StationaryRestrictions c f := by
  obtain ⟨f,_,ht,hu,hs⟩ := exists_lifted_color_function hinf hΛ hW emb inc hforce c hc
  exact ⟨f,ht,hu,hs⟩

/-- Every short named enumeration in f has, on a dense set, the same range as a ground restriction in W. -/
theorem decide_lifted_restriction (hQ : ClosedBelow (Order.succ Λ) (univ : Set Q)) (W₀ : ZFCMinus W)
    (hk : kappaSet κ ∈ W) (hΛ : Λ < κ) (hW : ClosedSequences W (Order.succ Λ))
    (c : PairColoring κ.ord.toType Λ.ord.toType) (f : Name Q)
    (hd : Name.ForcesSubset f (check (subsetCode (Descent.entry (κ := κ) (Λ := Λ)) univ)) ⊤)
    (hstat : Descent.StationaryRestrictions c f) {J : Type u} (hJ : #J ≤ Λ) (σ : J → Name Q)
    (p : Q) (hσ : ∀ i, (σ i).ForcesMem f p) :
    ∀ q ≤ p, ∃ s ≤ q, ∃ t : Set (κ.ord.toType × Λ.ord.toType), #t ≤ Λ ∧ subsetCode Descent.entry t ∈ W ∧
      (Name.mk J σ (fun _ => ⊤)).ForcesEq (check (subsetCode Descent.entry t)) s ∧
      Stationary (Descent.constraints c t) := by
  intro q hq
  let D := subsetCode (Descent.entry (κ := κ) (Λ := Λ)) univ
  obtain ⟨s,hs,g,hg⟩ := decide_checked_sequence hQ hJ σ D p (fun i => hd _ _ le_top (hσ i)) q hq
  have hpair (i : J) : ∃ a : κ.ord.toType × Λ.ord.toType, Descent.entry a = (g i).1 := by
    obtain ⟨a,_,he⟩ := mem_subsetCode.1 (g i).2
    exact ⟨a,he⟩
  choose e he using hpair
  let t := range e
  have ht : #t ≤ Λ := mk_range_le.trans hJ
  have eq : ZFSet.range (fun i => (g i).1) = subsetCode Descent.entry t := by
    apply ZFSet.ext; intro y; rw [ZFSet.mem_range,mem_subsetCode]
    exact ⟨fun ⟨i,hi⟩ => ⟨e i,mem_range_self i,(he i).trans hi⟩,fun ⟨_,⟨i,rfl⟩,h⟩ => ⟨i,(he i).symm.trans h⟩⟩
  refine ⟨s,hs,t,ht,small_restriction_mem W₀ hk hΛ hW t ht,eq ▸ range_forcesEq_check σ _ s hg,hstat s t ht ?_⟩
  apply (forcesSubset_check_left _ _ _).2
  intro y hy
  obtain ⟨_,⟨i,rfl⟩,rfl⟩ := mem_subsetCode.1 hy
  rw [he]
  exact Name.forcesMem_congr (hg i) (Name.forcesEq_refl _ _) (Name.forcesMem_mono (hs.trans hq) (hσ i))

/-- The coloring conclusion of Theorem 1.1 from Lemmas 2.5 and 3.5. -/
theorem stationaryPattern_of_forced_embedding (hκ : κ.IsRegular) (hinf : ℵ₀ ≤ Λ) (hΛ : Λ < κ)
    (hW : ClosedSequences W (Order.succ Λ)) (emb : W ↪ₑ[setLanguage] {x | HasHereditarySizeLE κ x})
    (inc : ∀ a, (emb a).1 = a.1) (hforce : ForcesCriticalEmbedding Q W κ)
    (hp : ∀ θ, ℵ₀ ≤ θ → θ < κ → θ ^< Λ < κ) (hQ : ClosedBelow (Order.succ Λ) (univ : Set Q))
    (c : PairColoring κ.ord.toType Λ.ord.toType) (hc : Coding.coloringGraphWith (vertex κ) (vertex Λ) c ∈ W) :
    ∃ (B : Set κ.ord.toType) (i : Λ.ord.toType), StationaryPattern c i B := by
  obtain ⟨f,ht,_,hs⟩ := exists_lifted_color_name hinf hΛ hW emb inc hforce c hc
  exact Descent.stationaryPattern_of_name hκ hinf hΛ hp hQ c f ht hs

end
end Forcing
