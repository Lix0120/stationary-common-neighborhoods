import StationaryPH.Extraction.Colors
import StationaryPH.Connectivity
import StationaryPH.Collapse.Closed

namespace Extraction
open Set Cardinal Forcing
universe u v
variable {κ μ : Cardinal.{u}}

/-- The order ideal on the full Boolean algebra of subsets. -/
def Ideal.orderIdeal {α : Type u} (I : Ideal α) : Order.Ideal (⊤ : BooleanSubalgebra (Set α)) :=
  ⟨⟨{s | I.Null s.1},fun _ _ h hn => I.subset h hn⟩,
    ⟨⟨∅,trivial⟩,I.empty⟩,fun s hs t ht => ⟨s ⊔ t,I.union hs ht,le_sup_left,le_sup_right⟩⟩

/-- Lemma 5.1 for an isomorphism between a powerset quotient and RO(P). -/
theorem Ideal.closedDense_of_regularOpen {α : Type u} (I : Ideal α) (hc : I.Complete μ)
    {P : Type v} [PartialOrder P] (sep : Separative P) (cl : ClosedBelow μ (univ : Set P))
    (e : IdealQuotient.Carrier I.orderIdeal ≃o RegularOpen P) :
    ∃ 𝒟 : Set (Set α), (∀ s ∈ 𝒟, I.Pos s) ∧ (∀ U, I.Pos U → ∃ d ∈ 𝒟, d ⊆ U) ∧ ClosedBelow μ 𝒟 := by
  let A : BooleanSubalgebra (Set α) := ⊤
  let J := I.orderIdeal
  let E := range (iota (P := P))
  have ce : ClosedBelow μ E := by
    intro δ hz hδ f hf hE
    choose q hq using hE
    have ha : Antitone q := fun i j hij => (iota_le_iota_iff sep _ _).1 (by rw [hq,hq]; exact hf hij)
    obtain ⟨r,_,hr⟩ := cl δ hz hδ q ha (fun _ => trivial)
    exact ⟨iota r,⟨_,rfl⟩,fun i => hq i ▸ (iota_le_iota_iff sep _ _).2 (hr i)⟩
  have comp : CompleteOn A J μ := ⟨fun _ _ _ => trivial,fun j h f hh => hc j h _ hh⟩
  have bot : e (IdealQuotient.mk J ⊥) = ⊥ := by
    obtain ⟨t,ht⟩ := IdealQuotient.mk_surjective J (e.symm ⊥)
    exact le_antisymm ((e.monotone (IdealQuotient.mk_mono J (show ⊥ ≤ t from bot_le))).trans_eq
      ((congrArg e ht).trans (e.apply_symm_apply ⊥))) bot_le
  obtain ⟨dense,closed⟩ := closedDense_of_quotient A J comp e.toOrderEmbedding bot E
    (fun _ ⟨p,h⟩ => h ▸ iota_ne_bot p) (fun b hb => by
      obtain ⟨p,h⟩ := iota_dense b hb; exact ⟨iota p,⟨p,rfl⟩,h⟩)
    ce (fun b _ => ⟨e.symm b,e.apply_symm_apply b⟩)
  let 𝒟 := {s : Set α | I.Pos s ∧ e (IdealQuotient.mk J ⟨s,trivial⟩) ∈ E}
  refine ⟨𝒟,fun _ h => h.1,?_,?_⟩
  · intro U hU
    obtain ⟨d,hd,hs⟩ := dense ⟨U,trivial⟩ hU
    exact ⟨d.1,hd,hs⟩
  · intro δ hz hδ f hf hm
    obtain ⟨d,hd,hs⟩ := closed δ hz hδ (fun i => ⟨f i,trivial⟩) (fun i j hij => hf hij) hm
    exact ⟨d.1,hd,hs⟩

/-- The conclusion of Corollary 8.2 at each cardinal with the ideal and
quotient of Eskew–Hayut, Theorem 56. -/
theorem corollary_8_2_of_quotient (hκ : κ.IsRegular) (hu : ℵ₀ < κ) (hμ : μ ≤ κ)
    {I : Ideal κ.ord.toType} (hI : I.Uniform κ) (hc : I.Complete κ) (hn : I.Normal)
    {P : Type v} [PartialOrder P] (sep : Separative P) (cl : ClosedBelow μ (univ : Set P))
    (e : IdealQuotient.Carrier I.orderIdeal ≃o RegularOpen P)
    {L : Type u} (hL : #L < μ) (c : PairColoring κ.ord.toType L) :
    ∃ (i : L) (X : Set κ.ord.toType),
      (∀ F : Finset κ.ord.toType, ↑F ⊆ X → Stationary (gamma c i X F)) ∧
        DiameterAfterDeletions (nonstationaryIdeal hκ hu) c i X 2 := by
  obtain ⟨𝒟,hp,hd,hl⟩ := I.closedDense_of_regularOpen (fun j h => hc j (h.trans_le hμ)) sep cl e
  obtain ⟨i,X,hX⟩ := common_neighbors_of_closedBelow hu hI hc hμ hL hp hd hl c
  have st (F : Finset κ.ord.toType) (h : ↑F ⊆ X) : Stationary (gamma c i X F) :=
    Classical.byContradiction (fun bad => (hX F h).2 hn (I.null_of_nonstationary hu hI hn _ bad))
  exact ⟨i,X,st,diameter_two hκ hu (fun _ h => h) (fun F h neg => neg (st F h))⟩

/-- Corollary 8.2 in the model of Eskew–Hayut, Theorem 56.
The collapse consists of partial functions from μ to μ⁺ of size less than μ. -/
theorem corollary_8_2_in_ideal_model
    (ideals : ∀ μ : Cardinal.{u}, μ.IsRegular → ℵ₀ < μ →
      ∃ I : Ideal (Order.succ μ).ord.toType, I.Uniform (Order.succ μ) ∧
        I.Complete (Order.succ μ) ∧ I.Normal ∧ Nonempty (IdealQuotient.Carrier I.orderIdeal ≃o
          RegularOpen (Collapse.Condition μ (Order.succ μ).ord.toType))) :
    ∀ (μ : Cardinal.{u}) (reg : μ.IsRegular), ℵ₀ < μ → ∀ Λ : Cardinal.{u}, ℵ₀ ≤ Λ → Λ < μ →
      ∀ c : PairColoring (Order.succ μ).ord.toType Λ.ord.toType,
        ∃ (i : Λ.ord.toType) (X : Set (Order.succ μ).ord.toType),
          (∀ F : Finset (Order.succ μ).ord.toType, ↑F ⊆ X → Stationary (gamma c i X F)) ∧
            DiameterAfterDeletions (nonstationaryIdeal (isRegular_succ reg.1) (reg.1.trans_lt (Order.lt_succ μ))) c i X 2 := by
  intro μ reg hu Λ _ hl c
  obtain ⟨I,uniform,complete,normal,⟨e⟩⟩ := ideals μ reg hu
  haveI : Infinite (Order.succ μ).ord.toType := infinite_iff.2 (by rw [mk_ord_toType]; exact hu.le.trans (Order.le_succ μ))
  exact corollary_8_2_of_quotient (isRegular_succ reg.1) (reg.1.trans_lt (Order.lt_succ μ)) (Order.le_succ μ)
    uniform complete normal (Collapse.Condition.separative reg.1) (Collapse.Condition.closedBelow reg) e
    ((mk_ord_toType Λ).trans_lt hl) c

end Extraction
