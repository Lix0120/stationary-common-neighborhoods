import StationaryPH.Square.FirstProjection

namespace Square.Jensen
open Set Function
open Constructible (ordinal ordinal_isOrdinal ordinal_rank_eq mem_ordinal)
open scoped Ordinal
universe u
noncomputable section

/-- A predicate is Σ₁ over Jα with parameters in Jα. -/
def SigmaPredicate (α : Ordinal.{u}) (A : Set ZFSet.{u}) : Prop :=
  SigmaAt α (fun v : Unit → (level α).toSet => (v ()).1 ∈ A)

namespace Projection

private theorem ordinal_domain {α γ : Ordinal.{u}} (le : γ ≤ α) :
    SigmaAt α (fun v : Unit → (level α).toSet => (v ()).1 ∈ ordinal (ω*γ)) := by
  rcases le.eq_or_lt with rfl|lt
  · apply (SigmaAt.uniform _ (SigmaDef.ordinalVar.{u} ())).congr
    intro v
    constructor
    · intro h
      have e := ordinal_rank_eq h
      have lt := (ordinal_mem_level γ _).1 (show ordinal (v ()).1.rank ∈ level γ from e.symm ▸ (v ()).2)
      exact mem_ordinal.2 ⟨_,lt,e⟩
    · rintro h
      exact (ordinal_isOrdinal _).mem h
  · let d : (level α).toSet := ⟨_,(ordinal_mem_level _ _).2 (Ordinal.mul_lt_mul_of_pos_left lt Ordinal.omega0_pos)⟩
    exact SigmaAt.param (fun _ : Unit => d) (SigmaDef.ofDelta.{u} (.pure (.mem (Sum.inl ()) (Sum.inr ()))))

/-- The diagonal of a partial Σ₁ surjection on d is a new Σ₁ subset of d. -/
theorem diagonal {α : Ordinal.{u}} {d : ZFSet.{u}} (p : Projects α d)
    (defD : SigmaPredicate α d.toSet) :
    ∃ B : ZFSet.{u}, B ⊆ d ∧ B ∉ level α ∧ SigmaPredicate α B.toSet := by
  obtain ⟨R,defR,unique,onto⟩ := p
  let B := d.sep (fun x => ∃ (s t : (level α).toSet), s.1 = x ∧ R ![s,t] ∧ x ∉ t.1)
  have spec (x : (level α).toSet) : x.1 ∈ B ↔ x.1 ∈ d ∧ ∃ t : (level α).toSet, R ![x,t] ∧ x.1 ∉ t.1 := by
    apply ZFSet.mem_sep.trans (and_congr_right (fun _ => ?_))
    constructor
    · rintro ⟨s,t,e,hr,h⟩; exact ⟨t,Subtype.ext e ▸ hr,h⟩
    · rintro ⟨t,hr,h⟩; exact ⟨x,t,rfl,hr,h⟩
  refine ⟨B,fun _ h => (ZFSet.mem_sep.1 h).1,?_,?_⟩
  · intro hb
    let b : (level α).toSet := ⟨B,hb⟩
    obtain ⟨x,hd,hr⟩ := onto b
    have iff : x.1 ∈ B ↔ x.1 ∉ B := by
      constructor
      · intro h
        obtain ⟨_,t,ht,nm⟩ := (spec x).1 h
        rw [unique x t b hd ht hr] at nm
        exact nm
      · exact fun h => (spec x).2 ⟨hd,b,hr,h⟩
    exact not_iff_self iff.symm
  · let f : Fin 2 → Option Unit := ![some (),none]
    let N := SigmaAt.uniform (α := α) _ (SigmaDef.ofDelta.{u} (PredicateDelta.pure (Delta.neg (Delta.mem (some ()) none))))
    apply (defD.conj (((defR.map f).conj N).ex)).congr
    intro v
    apply Iff.trans _ (spec (v ())).symm
    apply and_congr_right; intro _
    apply exists_congr; intro t
    have e : add v t ∘ f = ![v (),t] := by funext i; fin_cases i <;> rfl
    exact and_congr (iff_of_eq (congrArg R e)) Iff.rfl

/-- The two least ordinals in Jensen's Lemma 3.1 agree for Σ₁. -/
theorem projects_iff_new {α γ : Ordinal.{u}} (le : γ ≤ α) :
    Projects α (ordinal (ω*γ)) ↔
      ∃ B : ZFSet.{u}, B ⊆ ordinal (ω*γ) ∧ B ∉ level α ∧ SigmaPredicate α B.toSet := by
  have sub : ordinal (ω*γ) ⊆ level γ := by
    intro x hx; obtain ⟨i,hi,rfl⟩ := mem_ordinal.1 hx; exact (ordinal_mem_level _ _).2 hi
  exact ⟨fun p => diagonal p (ordinal_domain le),
    fun ⟨_,hb,hm,hd⟩ => of_new_subset le (hb.trans sub) hm hd⟩

/-- The least γ such that a partial Σ₁ function maps ωγ onto Jα. -/
def leastProjection (α : Ordinal.{u}) : Ordinal.{u} :=
  wellFounded_lt.min {γ | Projects α (ordinal (ω*γ))} ⟨α,projects_self α⟩

theorem least_spec (α : Ordinal.{u}) : Projects α (ordinal (ω*leastProjection α)) :=
  wellFounded_lt.min_mem {γ | Projects α (ordinal (ω*γ))} ⟨α,projects_self α⟩

theorem least_le {α γ : Ordinal.{u}} (p : Projects α (ordinal (ω*γ))) : leastProjection α ≤ γ :=
  le_of_not_gt (wellFounded_lt.not_lt_min _ _ p)

end Projection

/-- The largest ρ ≤ α for which each predicate in C is amenable on Jρ. -/
def projectum (α : Ordinal.{u}) (C : Set (Set ZFSet.{u})) :=
  sSup {δ : Ordinal.{u} | δ ≤ α ∧ ∀ A ∈ C, Amenable (level δ).toSet A}

theorem projectum_greatest (α : Ordinal.{u}) (C : Set (Set ZFSet.{u})) :
    IsGreatest {δ : Ordinal.{u} | δ ≤ α ∧ ∀ A ∈ C, Amenable (level δ).toSet A} (projectum α C) := by
  let S := {δ : Ordinal.{u} | δ ≤ α ∧ ∀ A ∈ C, Amenable (level δ).toSet A}
  have ne : S.Nonempty := ⟨0,Ordinal.zero_le _,fun _ _ x hx => (ZFSet.not_mem_empty _ (level_zero ▸ hx)).elim⟩
  have bound : BddAbove S := ⟨α,fun _ h => h.1⟩
  refine ⟨⟨csSup_le ne (fun _ h => h.1),?_⟩,fun _ h => le_csSup bound h⟩
  intro A hA x hx
  obtain ⟨β,lt,hxβ⟩ := mem_level.1 hx
  obtain ⟨δ,hδ,hβδ⟩ := (lt_csSup_iff bound ne).1 lt
  exact level_mono (le_csSup bound hδ) (hδ.2 A hA x (mem_level.2 ⟨β,hβδ,hxβ⟩))

abbrev firstProjectum (α : Ordinal.{u}) := projectum α (SigmaPredicate α)

theorem one_le_projectum {α : Ordinal.{u}} (hα : 0 < α) (C : Set (Set ZFSet.{u})) : 1 ≤ projectum α C :=
  (projectum_greatest _ _).2 ⟨Order.one_le_iff_pos.2 hα,fun A _ => Projection.amenable_one A⟩

theorem firstProjectum_le_projection {α γ : Ordinal.{u}} (p : Projection.Projects α (ordinal (ω*γ))) :
    firstProjectum α ≤ γ := by
  have h := (projectum_greatest α (SigmaPredicate α)).1
  by_contra! lt
  obtain ⟨B,sub,missing,defB⟩ := (Projection.projects_iff_new (lt.le.trans h.1)).1 p
  let d := ordinal (ω*γ)
  have dm : d ∈ level (firstProjectum α) := (ordinal_mem_level _ _).2 (Ordinal.mul_lt_mul_of_pos_left lt Ordinal.omega0_pos)
  have e : d.sep (· ∈ B.toSet) = B := ZFSet.ext fun _ => ZFSet.mem_sep.trans ⟨And.right,fun hb => ⟨sub hb,hb⟩⟩
  exact missing (level_mono h.1 (e ▸ h.2 B.toSet defB d dm))

private theorem materialPredicate {α : Ordinal.{u}} (b : (level α).toSet) : SigmaPredicate α b.1.toSet :=
  SigmaAt.param (fun _ : Unit => b) (SigmaDef.ofDelta.{u} (.pure (.mem (Sum.inl ()) (Sum.inr ()))))

private theorem strong_of_greatest {α ρ : Ordinal.{u}} (le : ρ ≤ α)
    (h : ∀ A, SigmaPredicate α A → Amenable (level ρ).toSet A) : Projection.AllAmenable ρ := by
  intro n F defF p
  let A := {z | ∃ x : (level ρ).toSet, x.1 = z ∧ F ρ ∅ (Projection.add p x)}
  have defA : SigmaPredicate ρ A := by
    let f : Option (Fin n) → Unit ⊕ Fin n := fun i => i.elim (Sum.inl ()) Sum.inr
    apply (SigmaAt.param p (defF.map f)).congr
    intro v
    have ev : Sum.elim v p ∘ f = Projection.add p (v ()) := by funext i; cases i <;> rfl
    change F ρ ∅ (Sum.elim v p ∘ f) ↔ _
    rw [ev]
    exact ⟨fun t => ⟨v (),rfl,t⟩,fun ⟨x,e,t⟩ => (Subtype.ext e : x = v ()) ▸ t⟩
  rcases le.eq_or_lt with rfl|lt
  · exact h A defA
  let b := (level ρ).sep (· ∈ A)
  have eq : b.toSet = A := Set.ext fun z => ZFSet.mem_sep.trans
    ⟨And.right,fun h => ⟨by obtain ⟨x,e,_⟩ := h; exact e ▸ x.2,h⟩⟩
  have bm : b ∈ level (Order.succ ρ) := by
    apply SigmaAt.mem_succ (fun _ hx => (ZFSet.mem_sep.1 hx).1) defA
    intro x; exact ZFSet.mem_sep.trans ⟨And.right,fun hx => ⟨x.2,hx⟩⟩
  change Amenable (level ρ).toSet A
  rw [← eq]
  exact h b.toSet (materialPredicate ⟨_,level_mono (Order.succ_le_iff.2 lt) bm⟩)

/-- Jensen §3. The first projectum of a nonempty level is strongly admissible. -/
theorem firstProjectum_stronglyAdmissible {α : Ordinal.{u}} (pos : 0 < α) :
    StronglyAdmissible (firstProjectum α) := by
  have h := (projectum_greatest α (SigmaPredicate α)).1
  have hρ := (Order.one_le_iff_pos.1 (one_le_projectum pos (SigmaPredicate α)))
  exact (strongAdmissible_iff hρ).1.2 (strong_of_greatest h.1 h.2)

end
end Square.Jensen
