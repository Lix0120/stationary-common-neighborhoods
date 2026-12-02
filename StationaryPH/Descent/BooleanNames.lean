import StationaryPH.Descent.Names
import StationaryPH.Descent.Distributive
import StationaryPH.Forcing.Boolean

namespace Descent
open Set Cardinal Extraction Extraction.InternalSets Forcing
universe u
noncomputable section
variable {κ Λ : Cardinal.{u}} {Q : Type u} [Preorder Q] [OrderTop Q]

private theorem entry_injective : Function.Injective (entry (κ := κ) (Λ := Λ)) := by
  intro a b h
  exact Prod.ext (ordinalValue_injective (ZFSet.pair_inj.1 h).1) (ordinalValue_injective (ZFSet.pair_inj.1 h).2)

def nameOfValues (b : κ.ord.toType → Λ.ord.toType → RegularOpen Q) : Name Q :=
  SubsetName.toName (P := Q) (K := κ.ord.toType × Λ.ord.toType) {a | a.2 ∈ (b a.1.1 a.1.2).val} entry

theorem nameOfValues_subset (b : κ.ord.toType → Λ.ord.toType → RegularOpen Q) (p : Q) :
    Name.ForcesSubset (nameOfValues b) (check (subsetCode (entry (κ := κ) (Λ := Λ)) univ)) p := by
  intro z q _ hz
  apply Name.forcesMem_of_dense; intro r hr
  obtain ⟨s,hs,⟨⟨a,t⟩,_⟩,_,he⟩ := hz r hr
  exact ⟨s,hs,Name.forcesMem_congr (Name.forcesEq_symm he) (Name.forcesEq_refl _ _)
    ((Name.forcesMem_check_iff (entry a) (subsetCode entry (univ : Set (κ.ord.toType × Λ.ord.toType))) s).2
      (mem_subsetCode.2 ⟨a,trivial,rfl⟩))⟩

theorem assigned_nameOfValues (b : κ.ord.toType → Λ.ord.toType → RegularOpen Q) (q : Q) (x i) :
    assigned (nameOfValues b) q x i ↔ q ∈ (b x i).val := by
  rw [assigned,nameOfValues,← SubsetName.forces_iff_mem _ entry_injective]
  constructor
  · intro H
    rw [← show (Heyting.Regular.toRegular (b x i).val).val = (b x i).val from (b x i).prop.eq]
    apply (mem_regularize _ _).2; intro p hp
    obtain ⟨r,hr,t,hrt,ht⟩ := H p hp
    exact ⟨r,hr,(b x i).val.lower hrt ht⟩
  · intro H p hp
    exact ⟨p,le_rfl,q,hp,H⟩

theorem totalOn_nameOfValues (b : κ.ord.toType → Λ.ord.toType → RegularOpen Q)
    (hb : ∀ x, ⨆ i, b x i = ⊤) : TotalOn (nameOfValues b) ⊤ κ Λ := by
  intro q _ x
  by_contra! h
  have hc (i : Λ.ord.toType) : iota q ≤ (b x i)ᶜ := by
    apply (iota_le_iff _ _).2; rw [Heyting.Regular.coe_compl,mem_lower_compl]
    intro r hr H
    exact h r hr i ((assigned_nameOfValues b r x i).2 H)
  have hz : iota q ≤ ⨅ i, (b x i)ᶜ := le_iInf hc
  rw [← compl_iSup,hb,compl_top] at hz
  exact iota_ne_bot q (bot_unique hz)

theorem unique_nameOfValues (b : κ.ord.toType → Λ.ord.toType → RegularOpen Q)
    (hb : ∀ x i j, i ≠ j → b x i ⊓ b x j = ⊥) (q : Q) (x : κ.ord.toType) (i j : Λ.ord.toType)
    (hi : assigned (nameOfValues b) q x i) (hj : assigned (nameOfValues b) q x j) : i = j := by
  by_contra h
  have he : iota q ≤ b x i ⊓ b x j := le_inf ((iota_le_iff _ _).2 ((assigned_nameOfValues _ _ _ _).1 hi))
    ((iota_le_iff _ _).2 ((assigned_nameOfValues _ _ _ _).1 hj))
  rw [hb x i j h] at he
  exact iota_ne_bot q (bot_unique he)

theorem positive_of_forced_restriction (b : κ.ord.toType → Λ.ord.toType → RegularOpen Q)
    (q : Q) (t : Set (κ.ord.toType × Λ.ord.toType))
    (ht : Name.ForcesSubset (check (subsetCode entry t)) (nameOfValues b) q) :
    (⨅ a : t, b a.val.1 a.val.2) ≠ ⊥ := by
  intro h
  have le : iota q ≤ ⨅ a : t, b a.val.1 a.val.2 := by
    apply le_iInf; intro a
    exact (iota_le_iff _ _).2 ((assigned_nameOfValues _ _ _ _).1 ((forcesSubset_check_left _ _ _).1 ht _ (mem_subsetCode.2 ⟨a.val,a.2,rfl⟩)))
  exact iota_ne_bot q (bot_unique (h ▸ le))

/-- A condition can decide every entry on a ground domain of cardinality ≤λ. -/
theorem decide_short_domain (hc : ClosedBelow (Order.succ Λ) (univ : Set Q))
    (f : Name Q) (ht : TotalOn f ⊤ κ Λ) {J : Type u} (hJ : #J ≤ Λ) (xs : J → κ.ord.toType) (q : Q) :
    ∃ r ≤ q, ∃ values : J → Λ.ord.toType, ∀ j, assigned f r (xs j) (values j) := by
  let D (j : J) : Set Q := {p | ∃ i : Λ.ord.toType, assigned f p (xs j) i}
  have hl (j : J) : IsLowerSet (D j) := fun _ _ h ⟨i,hi⟩ => ⟨i,Name.forcesMem_mono h hi⟩
  obtain ⟨r,hr,h⟩ := distributive_of_closed hc J (Order.lt_succ_iff.2 hJ) D hl
    (fun j p => ht p le_top (xs j)) q
  choose g hg using h
  exact ⟨r,hr,g,hg⟩

end
end Descent
