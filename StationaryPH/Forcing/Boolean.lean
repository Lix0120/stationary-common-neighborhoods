import StationaryPH.Forcing.Restriction
import Mathlib.Order.Heyting.Regular
import Mathlib.Order.UpperLower.Basic

namespace Forcing
open Set Heyting
universe u v
noncomputable section
variable {P : Type u} [Preorder P]

/-- The regular open algebra of the forcing order with its lower-set topology. -/
abbrev RegularOpen (P : Type u) [Preorder P] := Heyting.Regular (LowerSet P)

instance regularOpenCompleteBoolean : CompleteBooleanAlgebra (RegularOpen P) := by
  letI : CompleteLattice (RegularOpen P) := { Heyting.Regular.gi.liftCompleteLattice with
    toLattice := (inferInstance : Lattice (RegularOpen P)), top := ⊤, bot := ⊥,
    le_top := fun _ => le_top, bot_le := fun _ => bot_le }
  exact {
    (inferInstance : BooleanAlgebra (RegularOpen P)),
    (inferInstance : CompleteLattice (RegularOpen P)) with
    inf_sSup_le_iSup_inf := fun a S => by
      rw [inf_comm, ← le_himp_iff]
      apply sSup_le
      intro b hb
      exact le_himp_iff.mpr (by rw [inf_comm b a]; exact le_iSup₂ (f := fun b (_ : b ∈ S) => a ⊓ b) b hb)
    iInf_sup_le_sup_sInf := fun a S => by
      rw [← sdiff_le_iff]
      apply le_sInf
      intro b hb
      exact sdiff_le_iff.mpr (iInf₂_le (f := fun b (_ : b ∈ S) => a ⊔ b) b hb) }

/-- The Heyting complement consists of conditions with no extension in the lower set. -/
theorem mem_lower_compl (A : LowerSet P) (p : P) : p ∈ Aᶜ ↔ ∀ q ≤ p, q ∉ A := by
  rw [← LowerSet.Iic_le,le_compl_iff_disjoint_right,disjoint_iff_inf_le]
  exact ⟨fun h q hq hA => h ⟨hq,hA⟩, fun h _ hh => (h _ hh.1 hh.2).elim⟩

theorem mem_regularize (A : LowerSet P) (p : P) :
    p ∈ (Heyting.Regular.toRegular A).val ↔ ∀ q ≤ p, ∃ r ≤ q, r ∈ A := by
  change p ∈ Aᶜᶜ ↔ _
  simp only [mem_lower_compl,not_forall,not_not]
  simp

/-- The regular open set of a persistent predicate closed under dense extensions. -/
def RegularOpen.ofDense (f : P → Prop) (hm : ∀ {p q}, q ≤ p → f p → f q)
    (hd : ∀ p, (∀ q ≤ p, ∃ r ≤ q, f r) → f p) : RegularOpen P := by
  let A : LowerSet P := ⟨{p | f p}, fun _ _ h => hm h⟩
  refine ⟨A, SetLike.ext fun p => ?_⟩
  exact ⟨fun h => hd p ((mem_regularize A p).1 h), fun h =>
    (mem_regularize A p).2 (fun q hq => ⟨q,le_rfl,hm hq h⟩)⟩

theorem RegularOpen.eq_bot_iff (a : RegularOpen P) : a = ⊥ ↔ ∀ p : P, p ∉ a.val := by
  constructor
  · rintro rfl _; exact id
  · intro ha
    apply Subtype.ext
    exact SetLike.ext fun p => ⟨fun h => (ha p h).elim,False.elim⟩

/-- The canonical image of a forcing condition in the Boolean completion. -/
def iota (p : P) : RegularOpen P := Heyting.Regular.toRegular (LowerSet.Iic p)

theorem iota_le_iff (p : P) (b : RegularOpen P) : iota p ≤ b ↔ p ∈ b.val :=
  (Heyting.Regular.gi.gc _ _).trans LowerSet.Iic_le

theorem iota_ne_bot (p : P) : iota p ≠ ⊥ := by
  intro h
  exact (RegularOpen.eq_bot_iff _).1 h p ((iota_le_iff _ _).1 le_rfl)

theorem iota_dense (b : RegularOpen P) (hb : b ≠ ⊥) : ∃ p : P, iota p ≤ b := by
  by_contra! h
  exact hb ((RegularOpen.eq_bot_iff _).2 fun p hh => h p ((iota_le_iff p b).2 hh))

/-- In a separative order, failure of p ≤ q has an extension incompatible with q. -/
def Separative (P : Type u) [Preorder P] : Prop :=
  ∀ (p q : P), ¬ p ≤ q → ∃ r ≤ p, ∀ s ≤ r, ¬ s ≤ q

theorem iota_le_iota_iff (hs : Separative P) (p q : P) : iota p ≤ iota q ↔ p ≤ q := by
  rw [iota_le_iff]
  change p ∈ (Heyting.Regular.toRegular (LowerSet.Iic q)).val ↔ _
  rw [mem_regularize]
  constructor
  · intro h
    by_contra hn
    obtain ⟨r,hr,hi⟩ := hs p q hn
    obtain ⟨s,hs,hq⟩ := h r hr
    exact hi s hs hq
  · exact fun h r hr => ⟨r,le_rfl,hr.trans h⟩

def iotaEmbedding {Q : Type u} [PartialOrder Q] (hs : Separative Q) : Q ↪o RegularOpen Q where
  toFun := iota
  inj' := fun p q h => le_antisymm ((iota_le_iota_iff hs p q).1 h.le) ((iota_le_iota_iff hs q p).1 h.ge)
  map_rel_iff' := iota_le_iota_iff hs _ _

/-- Boolean value of the atomic membership x ∈ y for recursive names. -/
def memValue (x y : Name P) : RegularOpen P :=
  RegularOpen.ofDense (x.ForcesMem y) (fun h => Name.forcesMem_mono h) (fun _ => Name.forcesMem_of_dense)

@[simp] theorem mem_memValue (x y : Name P) (p : P) : p ∈ (memValue x y).val ↔ x.ForcesMem y p := Iff.rfl

/-- The canonical name for the generic subset of the ground forcing. -/
def genericTags : SubsetName P P := {s | s.1 = s.2}

theorem generic_value [OrderTop P] {w : P → ZFSet.{u}} (hw : Function.Injective w) (q : P) :
    memValue (check (w q)) (genericTags.toName w) = iota q := by
  apply Subtype.ext
  apply SetLike.ext
  intro p
  change Name.ForcesMem (check (w q)) (genericTags.toName w) p ↔ p ∈ (Heyting.Regular.toRegular (LowerSet.Iic q)).val
  rw [← SubsetName.forces_iff_mem _ hw,mem_regularize]
  constructor
  · intro h r hr
    obtain ⟨s,hs,t,hst,hqt⟩ := h r hr
    exact ⟨s,hs,(show q = t from hqt).symm ▸ hst⟩
  · intro h r hr
    obtain ⟨s,hs,hsq⟩ := h r hr
    exact ⟨s,hs,q,hsq,rfl⟩

/-- A join of truth values holds exactly when the union of the corresponding
lower sets is dense below the condition. -/
theorem mem_iSup_iff {J : Type v} (b : J → RegularOpen P) (p : P) :
    p ∈ (⨆ j, b j).val ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ j, r ∈ (b j).val := by
  have he : (⨆ j, b j) = Heyting.Regular.toRegular (⨆ j, (b j).val) := by
    apply le_antisymm
    · apply iSup_le
      intro j
      rw [← Heyting.Regular.toRegular_coe (b j)]
      exact Heyting.Regular.toRegular.monotone (le_iSup (fun j => (b j).val) j)
    · apply (Heyting.Regular.gi.gc _ _).2
      exact iSup_le (fun j => (show (b j).val ≤ (⨆ j, b j).val from le_iSup b j))
  rw [he,mem_regularize]
  simp

end
end Forcing
