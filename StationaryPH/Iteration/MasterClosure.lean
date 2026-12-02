import StationaryPH.Iteration.CountableClosure

namespace Forcing.SetFormula
open Set Cardinal Extraction FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {M N : Set ZFSet.{u}} {P : Type u} [Preorder P]

/-- If N is countably closed, the material image of a countably closed forcing is countably closed. -/
theorem omegaClosed_image (W : ZFCMinus M) (V : ZFCMinus N) (j : M ↪ₑ[setLanguage] N)
    (w : P → ZFSet.{u}) (hr : ZFSet.range w ∈ M) (order : ∀ p q, w q ⊆ w p ↔ p ≤ q)
    (cl : ∀ f : ℕ → P, Antitone f → ∃ q, ∀ n, q ≤ f n) (D : Levy.Poset.{u}) (hd : D.carrier = (j ⟨_,hr⟩).1)
    (hω : (j ⟨_,W.infinity⟩).1 = ZFSet.omega) (cn : ClosedOmega N) :
    ∀ f : ℕ → D.Condition, Antitone f → ∃ q, ∀ n, q ≤ f n := by
  let ρ : Fin 2 → M := ![⟨_,W.infinity⟩,⟨_,hr⟩]
  have src : (omegaClosedF (0 : Fin 2) 1).Realize ρ := by
    apply (omegaClosedF_iff W ρ 0 1 rfl).2
    intro g h hanti
    choose a ha using fun n => ZFSet.mem_range.1 (h n)
    have anti : Antitone a := by
      intro i k hik
      rcases lt_or_eq_of_le hik with hik | rfl
      · exact (order _ _).1 (by rw [ha,ha]; exact hanti k i hik)
      · rfl
    obtain ⟨q,hq⟩ := cl a anti
    exact ⟨w q,ZFSet.mem_range.2 ⟨q,rfl⟩,fun n => ha n ▸ (order q (a n)).2 (hq n)⟩
  have tgt := (omegaClosedF_iff V (j ∘ ρ) 0 1 hω).1 ((j.map_formula _ ρ).2 src)
  intro f hf
  let u := graph natCode (D.code ∘ f)
  have hc : D.carrier ∈ N := hd ▸ (j ⟨_,hr⟩).2
  have hu : u ∈ N := cn _ (fun n => V.transitive hc (D.code_mem _))
  have val (n) : valueAt u (natCode n) = D.code (f n) := valueAt_graph (f := D.code ∘ f) Coding.natCode_injective n
  obtain ⟨q,hq,hb⟩ := tgt ⟨_,hu⟩ (fun n => (val n).symm ▸ hd ▸ D.code_mem _) (fun n m h => by
    change valueAt u (natCode m) ⊆ valueAt u (natCode n)
    rw [val,val]; exact hf h.le)
  let p := D.ofMem q (hd ▸ hq)
  exact ⟨p,fun n => by change D.code (f n) ⊆ D.code (D.ofMem _ _); rw [D.code_ofMem,← val]; exact hb n⟩

theorem closedBelow_alephOne_of_omega (cl : ∀ f : ℕ → P, Antitone f → ∃ q, ∀ n, q ≤ f n) :
    ClosedBelow (ℵ₁ : Cardinal.{u}) (univ : Set P) := by
  intro δ hδ hd f ha _
  haveI : Nonempty δ.toType := Ordinal.toType_nonempty_iff_ne_zero.2 hδ.ne'
  have size : #δ.toType < ℵ₁ := (mk_toType δ).trans_lt (lt_ord.1 hd)
  haveI : Countable δ.toType := mk_le_aleph0_iff.1 (by simpa only [← succ_aleph0,Order.lt_succ_iff] using size)
  obtain ⟨a,onto⟩ := exists_surjective_nat δ.toType
  let g : ℕ → δ.toType := Nat.rec (a 0) (fun n i => max i (a (n+1)))
  have mono : Monotone g := monotone_nat_of_le_succ (fun _ => le_max_left _ _)
  have bound (n) : a n ≤ g n := by cases n with | zero => rfl | succ n => exact le_max_right _ _
  obtain ⟨p,hp⟩ := cl (f ∘ g) (ha.comp_monotone mono)
  exact ⟨p,trivial,fun i => by obtain ⟨n,rfl⟩ := onto i; exact (hp n).trans (ha (bound n))⟩

end
end Forcing.SetFormula

namespace Threading.Material
open Set Cardinal Extraction FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
variable {M N : Set ZFSet.{u}} {κ : Cardinal.{u}} {A : Type u} [AddCommGroup A]

/-- Countable closure of j(R) below the master condition in Lemma 7.4. -/
theorem master_closed (W : ZFCMinus M) (V : ZFCMinus N) (j : M ↪ₑ[setLanguage] N)
    (hr : κ.IsRegular) (hu : ℵ₀ < κ) (c : A ↪ ZFSet.{u})
    (r : ZFSet.range (Approx.code (entryCoding (K := κ.ord.toType) c)) ∈ M) (D : Levy.Poset.{u})
    (hd : D.carrier = (j ⟨_,r⟩).1) (hω : (j ⟨_,W.infinity⟩).1 = ZFSet.omega) (cn : ClosedOmega N) (m : D.Condition) :
    ClosedBelow (ℵ₁ : Cardinal.{u}) (univ : Set (Iic m)) := by
  have cl := omegaClosed_image W V j _ r (fun _ _ => Approx.code_subset _) (Approx.countably_closed hr hu) D hd hω cn
  exact closedBelow_alephOne_of_omega (Cone.closed cl m)

end Threading.Material
