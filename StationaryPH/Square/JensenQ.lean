import StationaryPH.Square.HullCoherence

namespace Square.Jensen
open Set FirstOrder Forcing Forcing.SetFormula
open Constructible (ordinal)
universe u
noncomputable section
open Hull

/-- Clauses (i)–(iv) in Jensen's definition of Q, before restriction to
limit cardinals. -/
structure WitnessHulls (φ : predicateLanguage.Sentence) (B : ZFSet.{u}) (α β : Ordinal.{u}) : Prop where
  witness : Witness φ (B ∩ ordinal α) α β
  least : ¬ ∃ ξ < β, Witness φ (B ∩ ordinal α) α ξ
  bounded : BoundedHulls β α

theorem WitnessHulls.unique {φ : predicateLanguage.Sentence} {B : ZFSet.{u}} {α β γ : Ordinal.{u}}
    (s : WitnessHulls φ B α β) (t : WitnessHulls φ B α γ) : β = γ :=
  le_antisymm (le_of_not_gt fun h => s.least ⟨γ,h,t.witness⟩) (le_of_not_gt fun h => t.least ⟨β,h,s.witness⟩)

open Classical in
def seeds (B : ZFSet.{u}) (α : Ordinal.{u}) : Finset ZFSet.{u} := {ordinal α,B ∩ ordinal α}

theorem WitnessHulls.seeds_subset {φ : predicateLanguage.Sentence} {B : ZFSet.{u}} {α β : Ordinal.{u}}
    (s : WitnessHulls φ B α β) : (seeds B α : Set _) ⊆ (level β).toSet := by
  intro x hx
  simp only [seeds,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hx
  exact hx.elim (fun e => e.symm ▸ ordinal_mem_of_lt s.witness.1) (fun e => e.symm ▸ s.witness.2.1)

theorem WitnessHulls.club {φ : predicateLanguage.Sentence} {B : ZFSet.{u}} {α β : Ordinal.{u}}
    (s : WitnessHulls φ B α β) :
    (∀ ξ < α, ∃ δ ∈ Hull.row β α (seeds B α), ξ < δ) ∧
    (∀ δ < α, Square.Acc (Hull.row β α (seeds B α)) δ → δ ∈ Hull.row β α (seeds B α)) :=
  ⟨row_cofinal s.witness.1 s.seeds_subset s.bounded,fun _ _ => row_closed s.witness.1 s.seeds_subset s.bounded ‹_›⟩

theorem image_seeds {φ : predicateLanguage.Sentence} {B : ZFSet.{u}} {α β δ γ : Ordinal.{u}}
    (w : Witness φ (B ∩ ordinal δ) δ γ) (j : (level γ).toSet ↪ₑ[setLanguage] (level β).toSet)
    (m : MapsOrdinal j δ α) (b : (j ⟨B ∩ ordinal δ,w.2.1⟩).1 = B ∩ ordinal α) :
    Hull.image j (seeds B δ) = (seeds B α : Set _) := by
  ext y
  simp only [Hull.image,seeds,Set.mem_setOf_eq,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨x,h,rfl⟩
    exact h.elim (fun e => Or.inl ((congrArg (fun z => (j z).1) (show x = mark m.below from Subtype.ext e)).trans m.sends))
      (fun e => Or.inr ((congrArg (fun z => (j z).1) (show x = ⟨B ∩ ordinal δ,w.2.1⟩ from Subtype.ext e)).trans b))
  · rintro (rfl | rfl)
    · exact ⟨mark m.below,Or.inl rfl,m.sends⟩
    · exact ⟨⟨_,w.2.1⟩,Or.inr rfl,b⟩

/-- Jensen, Lemma 6.4 under the four witness and hull conditions. At a limit point
the range of the inverse collapse is the limit hull. The inverse collapse
maps the two marked parameters to the marks at α and preserves the club row. -/
theorem WitnessHulls.limit {φ : predicateLanguage.Sentence} {B : ZFSet.{u}} {α β δ : Ordinal.{u}}
    (s : WitnessHulls φ B α β) (hlt : δ < α) (acc : Square.Acc (Hull.row β α (seeds B α)) δ) :
    ∃ γ : Ordinal.{u}, ∃ t : WitnessHulls φ B δ γ, ∃ j : (level γ).toSet ↪ₑ[setLanguage] (level β).toSet,
      MapsOrdinal j δ α ∧ (j ⟨B ∩ ordinal δ,t.witness.2.1⟩).1 = B ∩ ordinal α ∧
      Hull.row γ δ (seeds B δ) = Hull.row β α (seeds B α) ∩ Iio δ ∧
      ∃ θ : Ordinal.{u}, Order.IsSuccLimit θ ∧ point β α (seeds B α) θ = δ ∧
        (∀ i < θ, point β α (seeds B α) i < δ) ∧
        Set.range (fun x : (level γ).toSet => (j x).1) = stage β α (seeds B α) θ := by
  have hT := s.seeds_subset
  obtain ⟨η,_,eq,_⟩ := exists_stop s.witness.1 hT s.bounded
  obtain ⟨θ,lim,he,lt⟩ := acc_index s.witness.1.le hT acc ⟨η,hlt.le.trans eq.ge⟩
  let S := stage β α (seeds B α) θ
  have el : Elementary β S := hull_elementary _ _ _
  have initial (ξ) (hξ : ξ < α) : ordinal ξ ∈ S ↔ ξ < δ := by
    have hi : Initial α S := hull_initial _ _ _
    rw [mem_cut hi hξ]
    exact (congrArg (fun z => ξ < z) ((point_eq β α (seeds B α) θ).symm.trans he)).to_iff
  have sub : (seeds B α : Set _) ⊆ S := fun _ hz => subset_hull α (parameters_subset s.witness.1.le hT _) (Or.inl hz)
  have aS : ordinal α ∈ S := sub (by simp [seeds])
  have bS : B ∩ ordinal α ∈ S := sub (by simp [seeds])
  obtain ⟨γ,w,min,j,onto,img,fix,top,b⟩ := least_witness_collapse_range hlt.le S el.choose el.choose_spec initial aS φ B bS
    s.witness s.least
  have m : MapsOrdinal j δ α := ⟨w.1,fix,top⟩
  have hr (x : (level γ).toSet) : (j x).1 ∈ S := (img x).choose_spec.1.symm ▸ (img x).choose.2
  let t : WitnessHulls φ B δ γ := ⟨w,min,m.boundedHulls_of_limit j hT s.witness.1.le lim lt hr⟩
  have eT := image_seeds w j m b
  have er := m.row_eq j s.witness.1.le (seeds B δ : Set _) t.seeds_subset (eT.symm ▸ he) (eT.symm ▸ lt)
  refine ⟨γ,t,j,m,b,er.trans (congrArg (fun T => Hull.row β α T ∩ Iio δ) eT),θ,lim,he,lt,?_⟩
  exact Set.Subset.antisymm (fun _ ⟨x,e⟩ => e ▸ hr x) (fun x hx => onto ⟨x,hx⟩)

end
end Square.Jensen
