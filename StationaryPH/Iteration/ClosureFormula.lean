import StationaryPH.Iteration.NamedSequence
import StationaryPH.Iteration.MasterShape

namespace Forcing.SetFormula
open Set Cardinal FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {α : Type}

def sequenceStep (g n d : α) : Fml α := exIn d fun i y => hasEdge (i g) (i n) y ⊓
  allIn (i n) fun j m => allIn (j (i d)) fun k z =>
    (hasEdge (k (j (i g))) (k m) z).imp (isSubset z (k (j y)))

def sequenceBound (g ω d : α) : Fml α := exIn d fun i b =>
  allIn (i ω) fun j n => allIn (j (i d)) fun k y => (hasEdge (k (j (i g))) (k n) y).imp (isSubset y (k (j b)))

def sequenceClosed (ω d : α) : Fml α := allSets fun i g =>
  (allIn (i ω) fun j n => sequenceStep (j g) n (j (i d))).imp (sequenceBound g (i ω) (i d))

theorem realizes_sequenceClosed {W : Set ZFSet.{u}} (w : ZFCMinus W) {P : Type u} [Preorder P]
    (v : P → ZFSet.{u}) (order : ∀ p q, v q ⊆ v p ↔ p ≤ q) (closed : ∀ f : ℕ → P, Antitone f → ∃ q, ∀ n, q ≤ f n)
    (ρ : α → W) (ω d : α) (hω : (ρ ω).1 = ZFSet.omega) (hD : (ρ d).1 = ZFSet.range v) :
    (sequenceClosed ω d).Realize ρ := by
  simp only [sequenceClosed,sequenceStep,sequenceBound,realize_allSets,Language.Formula.realize_imp,
    realize_allIn w.transitive,realize_exIn w.transitive,realize_hasEdge w.transitive,realize_isSubset w.transitive,
    Language.Formula.realize_inf,extend,Sum.elim_inl,Sum.elim_inr,exists_prop,hω,hD,← range_natCode_omega]
  intro g H
  have step (n : ℕ) := H (natCode n) (ZFSet.mem_range.2 ⟨n,rfl⟩)
  choose y hy edge earlier using step
  choose f hf using fun n => ZFSet.mem_range.1 (hy n)
  have mem (n m : ℕ) (h : m < n) : natCode.{u} m ∈ natCode n := (mem_natCode_iff n _).2 ⟨⟨m,h⟩,rfl⟩
  have anti : Antitone f := by
    intro n k h
    rcases lt_or_eq_of_le h with h|rfl
    · apply (order _ _).1; rw [hf,hf]; exact earlier k _ (mem _ _ h) _ (hy n) (edge n)
    · rfl
  obtain ⟨b,hb⟩ := closed f anti
  refine ⟨v b,ZFSet.mem_range.2 ⟨b,rfl⟩,?_⟩
  intro z hz x hx hpair
  obtain ⟨n,rfl⟩ := ZFSet.mem_range.1 hz
  have le := earlier (n+1) (natCode n) (mem _ _ (Nat.lt_succ_self _)) x hx hpair
  rw [← hf] at le; exact fun _ h => (order _ _).2 (hb (n+1)) (le h)

private theorem ex_below {P : Type u} [Preorder P] {T : Set (Name P)} {α : Type} {a : α} {B : Body α}
    {ρ : α → T} {p : P} (x : T) (hx : x.1.ForcesMem (ρ a).1 p) (h : Holds T (B Sum.inl (.inr ())) (addArg ρ x) p) :
    Holds T (exIn a B) ρ p := (holds_exIn ..).2 fun q hq => ⟨q,le_rfl,x,Name.forcesMem_mono hq hx,forces_mono _ _ _ _ hq h⟩

end
end Forcing.SetFormula

namespace Forcing.ForcedEmbedding
open Set Cardinal FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {κ : Cardinal.{u}} {W : Set ZFSet.{u}} {S : Type u} [Preorder S] [OrderTop S]
variable (j : ForcedEmbedding W κ S ⊤) {α : Type} [Finite α]

private theorem step_of_antitone (ρ : α → j.T) (g n d : α) (t : S) (f N : ℕ → j.T) (i : ℕ)
    (nat : ∀ k, (N k).1.ForcesEq (check (natCode k)) t) (hG : (ρ g).1.ForcesEq (Name.graphSeq (fun k => (f k).1)) t)
    (hi : (ρ n).1.ForcesEq (check (natCode i)) t) (mem : ∀ k, (f k).1.ForcesMem (ρ d).1 t)
    (anti : ∀ k l, k ≤ l → (f k).1.ForcesSubset (f l).1 t) :
    Holds j.T (sequenceStep g n d) ρ t := by
  let ρ₁ := addArg ρ (f i)
  apply SetFormula.ex_below (ρ := ρ) (a := d) (f i) (mem i)
  apply (holds_inf ..).2
  refine ⟨(j.sequence_edge ρ₁ le_top (.inl g) (.inl n) (.inr ()) f i N nat hG hi).2 (Name.forcesEq_refl _ _),?_⟩
  let k (z : (natCode.{u} i).toSet) := ((mem_natCode_iff i z.1).1 z.2).choose
  have hk (z : (natCode.{u} i).toSet) : natCode (k z).1 = z.1 := ((mem_natCode_iff i z.1).1 z.2).choose_spec
  have hi' : (ρ₁ (.inl n)).1.ForcesEq (check (natCode i)) t := hi
  apply (holds_allIn_ground (Sum.inl n) _ ρ₁ t (natCode i) hi' (fun z => N (k z).1) (fun z => (hk z) ▸ nat _)).2
  intro z; rw [allIn,holds_allSets]
  intro x u hu _ v hv edge
  let ρ' := addArg (addArg ρ₁ (N (k z).1)) x
  have vt := hv.trans hu
  have he := (j.sequence_edge ρ' le_top (.inl (.inl (.inl g))) (.inl (.inr ())) (.inr ()) f (k z).1 N
    (fun k => Name.forcesEq_mono vt (nat k)) (Name.forcesEq_mono vt hG) (Name.forcesEq_mono vt (nat _))).1 edge
  apply (j.holds_subset ρ' le_top (.inr ()) (.inl (.inl (.inr ())))).2
  exact Name.forcesSubset_trans (Name.forcesSubset_of_eq he) (Name.forcesSubset_mono vt (anti _ _ (k z).2.le))

/-- Internal countable closure gives the lower bounds of the named second forcing. -/
theorem countablyClosed_of_formula (ω D : j.T) (checked : ω.1.ForcesEq (check ZFSet.omega) ⊤)
    (seq : ∀ (f : ℕ → Name S) (s : S), (∀ n, (f n).ForcesMem j.target s) → (Name.graphSeq f).ForcesMem j.target s)
    (closed : Holds j.T (sequenceClosed (0 : Fin 2) 1) ![ω,D] ⊤) : NameIteration.CountablyClosed D.1 := by
  intro f s mem anti
  have nat_in (n : ℕ) : natCode.{u} n ∈ ZFSet.omega := range_natCode_omega ▸ ZFSet.mem_range.2 ⟨n,rfl⟩
  let N (n : ℕ) : j.T := ⟨check (natCode n),j.transitive ω.1 _ ⊤ le_rfl ω.2
    (Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_symm checked) ((Name.forcesMem_check_iff _ _ _).2 (nat_in n)))⟩
  choose F eq using fun n => j.local_member le_top (Name.forcesMem_mono (le_top : s ≤ ⊤) D.2) (mem n)
  have Fmem (n : ℕ) := Name.forcesMem_congr (Name.forcesEq_symm (eq n)) (Name.forcesEq_refl _ _) (mem n)
  have Fanti (n k : ℕ) (h : n ≤ k) := Name.forcesSubset_trans (Name.forcesSubset_of_eq (eq n))
    (Name.forcesSubset_trans (anti n k h) (Name.forcesSubset_of_eq (Name.forcesEq_symm (eq k))))
  obtain ⟨G,hG⟩ := extend_local_name j.target ⊤ s j.seed (Name.graphSeq (fun n => (F n).1))
    (seq _ s (fun n => Name.forcesMem_mono le_top (F n).2))
  let ρ : Fin 2 → j.T := ![ω,D]
  let ρ₁ := addArg ρ G
  have idx (z : (ZFSet.omega : ZFSet.{u}).toSet) : ∃ n : ℕ, natCode n = z.1 := ZFSet.mem_range.1 (by rw [range_natCode_omega]; exact z.2)
  choose k hk using idx
  have good : Holds j.T (allIn (Sum.inl (0 : Fin 2)) fun l n => sequenceStep (l (.inr ())) n (l (.inl 1))) ρ₁ s := by
    have wq : (ρ₁ (.inl 0)).1.ForcesEq (check ZFSet.omega) s := Name.forcesEq_mono le_top checked
    apply (holds_allIn_ground (Sum.inl 0) _ ρ₁ s ZFSet.omega wq (fun z => N (k z))
      (fun z => (Name.forcesEq_check_iff _ _ _).2 (hk z))).2
    intro z
    exact j.step_of_antitone (addArg ρ₁ (N (k z))) _ _ _ s F N (k z) (fun _ => Name.forcesEq_refl _ _) hG (Name.forcesEq_refl _ _) Fmem Fanti
  obtain ⟨t,ht,b,hm,hb⟩ := (holds_exIn ..).1 (((holds_allSets ..).1 closed G) s le_top good) s le_rfl
  refine ⟨t,ht,b.1,hm,?_⟩
  intro n
  let ρ₂ := addArg ρ₁ b
  let ρ₃ := addArg ρ₂ (N n)
  let ρ₄ := addArg ρ₃ (F n)
  have nn : (N n).1.ForcesMem ω.1 t := Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_symm (Name.forcesEq_mono le_top checked)) ((Name.forcesMem_check_iff _ _ _).2 (nat_in n))
  have E := ((holds_allSets ..).1 (((holds_allSets ..).1 hb (N n)) t le_rfl nn) (F n)) t le_rfl (Name.forcesMem_mono ht (Fmem n))
  have pair := (j.sequence_edge ρ₄ le_top (.inl (.inl (.inl (.inr ())))) (.inl (.inr ())) (.inr ()) F n N
    (fun _ => Name.forcesEq_refl _ _) (Name.forcesEq_mono ht hG) (Name.forcesEq_refl _ _)).2 (Name.forcesEq_refl _ _)
  exact Name.forcesSubset_trans (Name.forcesSubset_of_eq (Name.forcesEq_symm (Name.forcesEq_mono ht (eq n))))
    ((j.holds_subset ρ₄ le_top (.inr ()) (.inl (.inl (.inr ())))).1 (E t le_rfl pair))

end
end Forcing.ForcedEmbedding

namespace Forcing.ForcedEmbedding
open Set Cardinal FirstOrder Extraction Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {κ : Cardinal.{u}} {W : Set ZFSet.{u}} {S : Type u} [Preorder S] [OrderTop S]
variable (j : ForcedEmbedding W κ S ⊤)

/-- The two-step forcing is countably closed when the second forcing is the image of a countably closed material poset. -/
theorem closed_iteration_of_image {P : Type u} [Preorder P] (w : P → ZFSet.{u}) (rw : ZFSet.range w ∈ W)
    (order : ∀ p q, w q ⊆ w p ↔ p ≤ q) (hP : ∀ f : ℕ → P, Antitone f → ∃ q, ∀ n, q ≤ f n)
    (hκ : ℵ₀ < κ) (hS : ClosedBelow (ℵ₁ : Cardinal.{u}) (univ : Set S))
    (seq : ∀ (f : ℕ → Name S) (s : S), (∀ n, (f n).ForcesMem j.target s) → (Name.graphSeq f).ForcesMem j.target s)
    (m : Name S) (hm : m.ForcesMem (j.image ⟨_,rw⟩).1 ⊤) :
    ClosedBelow (ℵ₁ : Cardinal.{u}) (univ : Set (NameIteration.Condition (j.image ⟨_,rw⟩).1 m)) := by
  let ω : W := ⟨ZFSet.omega,j.source.infinity⟩
  let D : W := ⟨_,rw⟩
  let ρ : Fin 2 → W := ![ω,D]
  let φ := sequenceClosed (0 : Fin 2) 1
  have src := realizes_sequenceClosed j.source w order hP ρ 0 1 rfl rfl
  have tgt : Holds j.T φ ![j.image ω,j.image D] ⊤ := by
    have H := j.elementary φ ρ src
    have eq : j.image ∘ ρ = ![j.image ω,j.image D] := by funext k; fin_cases k <;> rfl
    exact eq ▸ H
  exact NameIteration.closedBelow _ _ hS hm (j.countablyClosed_of_formula _ _ (j.fixed_of_mem_ordinal (Levy.omega_mem_ordinalSet hκ)) seq tgt)

end
end Forcing.ForcedEmbedding
