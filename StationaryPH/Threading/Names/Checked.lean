import StationaryPH.Forcing.RegularPreservation

namespace Threading.Checked
open Set Forcing Forcing.SetFormula
universe u v
variable {P : Type u} {J : Type v} [Small.{u} J] [Preorder P] [OrderTop P] {T : Set (Name P)} {α : Type}

omit [OrderTop P] in
private theorem replaceArg (ρ : α → T) (B : Body α) (p : P) {x y : T} (h : x.val.ForcesEq y.val p) :
    Holds T (B Sum.inl (.inr ())) (addArg ρ x) p ↔ Holds T (B Sum.inl (.inr ())) (addArg ρ y) p :=
  forces_congr _ _ _ _ _ _ (fun j => by rcases j with i|⟨⟩; exact Name.forcesEq_refl _ _; exact h) (fun i => i.elim0)

/-- Forced bounded quantifiers over a checked ground set. -/
theorem allIn_iff (v : J → ZFSet.{u}) (cv : J → T) (hv : ∀ i, (cv i).1 = check (v i))
    (d : α) (B : Body α) (ρ : α → T) (hd : (ρ d).1 = check (ZFSet.range v)) (p : P) :
    Holds T (allIn d B) ρ p ↔ ∀ i, Holds T (B Sum.inl (.inr ())) (addArg ρ (cv i)) p := by
  constructor
  · intro H i
    apply (holds_allSets _ _ _).1 H (cv i) p le_rfl
    change (cv i).1.ForcesMem (ρ d).1 p
    rw [hv,hd]
    exact (Name.forcesMem_check_iff _ _ _).2 (ZFSet.mem_range.2 ⟨i,rfl⟩)
  · intro H
    apply (holds_allSets _ _ _).2
    intro x q hq hx
    change x.1.ForcesMem (ρ d).1 q at hx
    rw [hd] at hx
    apply forces_of_dense
    intro r hr
    obtain ⟨s,hs,y,hy,he⟩ := Name.dense_check_eq hx r hr
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hy
    refine ⟨s,hs,(replaceArg ρ B s (x := x) (y := cv i) ?_).2 (forces_mono _ _ _ _ ((hs.trans hr).trans hq) (H i))⟩
    rwa [hv]

theorem exIn_iff (v : J → ZFSet.{u}) (cv : J → T) (hv : ∀ i, (cv i).1 = check (v i))
    (d : α) (B : Body α) (ρ : α → T) (hd : (ρ d).1 = check (ZFSet.range v)) (p : P) :
    Holds T (exIn d B) ρ p ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ i, Holds T (B Sum.inl (.inr ())) (addArg ρ (cv i)) r := by
  rw [holds_exIn]
  constructor
  · intro H q hq
    obtain ⟨r,hr,x,hx,h⟩ := H q hq
    rw [hd] at hx
    obtain ⟨s,hs,y,hy,he⟩ := Name.dense_check_eq hx r le_rfl
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hy
    refine ⟨s,hs.trans hr,i,(replaceArg ρ B s (x := x) (y := cv i) ?_).1 (forces_mono _ _ _ _ hs h)⟩
    rwa [hv]
  · intro H q hq
    obtain ⟨r,hr,i,h⟩ := H q hq
    refine ⟨r,hr,cv i,?_,h⟩
    rw [hv,hd]
    exact (Name.forcesMem_check_iff _ _ _).2 (ZFSet.mem_range.2 ⟨i,rfl⟩)

end Threading.Checked
