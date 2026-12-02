import StationaryPH.Forcing.Boolean
import StationaryPH.Forcing.Truth
import StationaryPH.QuotientIdeal

namespace Forcing
open Set Extraction
universe u v w
noncomputable section
variable {Q : Type u} [Preorder Q]

/-- A family of filters through every condition, used to test Boolean values. -/
structure FilterFamily (L : Type v) (Q : Type u) [Preorder Q] where
  filter : L → Set Q
  nonempty : ∀ l, (filter l).Nonempty
  up : ∀ l, IsUpperSet (filter l)
  dir : ∀ l, DirectedOn (· ≥ ·) (filter l)
  covering : ∀ q, ∃ l, q ∈ filter l

namespace FilterFamily
variable {L : Type v} (F : FilterFamily L Q)

def hits (l : L) (a : RegularOpen Q) := ∃ p ∈ F.filter l, p ∈ a.val

theorem hits_mono {l : L} {a b : RegularOpen Q} (h : a ≤ b) : F.hits l a → F.hits l b :=
  fun ⟨p,hp,ha⟩ => ⟨p,hp,h ha⟩

@[simp] theorem hits_top (l : L) : F.hits l ⊤ := by
  obtain ⟨p,hp⟩ := F.nonempty l
  exact ⟨p,hp,trivial⟩

@[simp] theorem not_hits_bot (l : L) : ¬ F.hits l ⊥ := fun ⟨_,_,h⟩ => h

theorem le_iff (a b : RegularOpen Q) : a ≤ b ↔ ∀ l, F.hits l a → F.hits l b := by
  refine ⟨fun h l => F.hits_mono h, ?_⟩
  intro h p ha
  by_contra hb
  have hreg := (mem_regularize b.val p).2
  have hn : ¬ ∀ q ≤ p, ∃ r ≤ q, r ∈ b.val := fun hd => hb (b.prop.eq ▸ hreg hd)
  push_neg at hn
  obtain ⟨q,hq,hn⟩ := hn
  obtain ⟨l,hl⟩ := F.covering q
  obtain ⟨r,hr,hrb⟩ := h l ⟨q,hl,a.val.lower hq ha⟩
  obtain ⟨s,_,hsq,hsr⟩ := F.dir l q hl r hr
  exact hn s hsq (b.val.lower hsr hrb)

theorem eq_iff (a b : RegularOpen Q) : a = b ↔ ∀ l, F.hits l a ↔ F.hits l b :=
  ⟨fun h _ => h ▸ Iff.rfl, fun h => le_antisymm ((F.le_iff ..).2 fun l => (h l).1)
    ((F.le_iff ..).2 fun l => (h l).2)⟩

theorem eq_bot_iff (a : RegularOpen Q) : a = ⊥ ↔ ∀ l, ¬ F.hits l a := by
  simp only [F.eq_iff,F.not_hits_bot,iff_false]

theorem hits_inf (l : L) (a b : RegularOpen Q) :
    F.hits l (a ⊓ b) ↔ F.hits l a ∧ F.hits l b := by
  refine ⟨fun h => ⟨F.hits_mono inf_le_left h,F.hits_mono inf_le_right h⟩,?_⟩
  rintro ⟨⟨p,hp,ha⟩,q,hq,hb⟩
  obtain ⟨r,hr,hrp,hrq⟩ := F.dir l p hp q hq
  exact ⟨r,hr,⟨a.val.lower hrp ha,b.val.lower hrq hb⟩⟩

/-- Equality of membership values from equality in all the generic interpretations. -/
theorem memValue_eq_of_val {x y z : Name Q} {T : Set (Name Q)} (hT : HereditaryNames T)
    (hG : ∀ l, AtomicGeneric T (F.filter l)) (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (he : ∀ l, y.val (F.filter l) = z.val (F.filter l)) :
    memValue x y = memValue x z := by
  apply (F.eq_iff _ _).2
  intro l
  change (∃ p ∈ F.filter l, x.ForcesMem y p) ↔ ∃ p ∈ F.filter l, x.ForcesMem z p
  rw [← (hG l).mem_iff hT hx hy, ← (hG l).mem_iff hT hx hz, he l]

end FilterFamily

namespace BooleanKernel
variable {A : Type u} {B : Type v} [BooleanAlgebra A] [BooleanAlgebra B]

/-- The null ideal of the Boolean map. -/
def ideal (f : BoundedLatticeHom A B) : Order.Ideal A where
  carrier := {a | f a = ⊥}
  lower' := fun _ _ h he => le_antisymm (le_trans (OrderHomClass.mono f h) he.le) bot_le
  nonempty' := ⟨⊥,map_bot f⟩
  directed' := fun a ha b hb => ⟨a ⊔ b,by change f (a ⊔ b) = ⊥; rw [map_sup,ha,hb,sup_idem],
    le_sup_left,le_sup_right⟩

@[simp] theorem mem_ideal (f : BoundedLatticeHom A B) (a : A) : a ∈ ideal f ↔ f a = ⊥ := Iff.rfl

instance isProper [Nontrivial B] (f : BoundedLatticeHom A B) : (ideal f).IsProper where
  ne_univ h := top_ne_bot (α := B) (by
    have ht : (⊤ : A) ∈ (↑(ideal f) : Set A) := h.symm ▸ mem_univ _
    change f ⊤ = ⊥ at ht
    rwa [map_top] at ht)

/-- The induced order embedding of the quotient Boolean algebra. -/
def quotientEmbedding (f : BoundedLatticeHom A B) : IdealQuotient.Carrier (ideal f) ↪o B := by
  let R := IdealQuotient.Repr (ideal f)
  have iff_le (a b : R) : f a ≤ f b ↔ a ≤ b := by
    change f a ≤ f b ↔ f ((a : A) \ b) = ⊥
    rw [map_sdiff',sdiff_eq_bot_iff]
  let g : IdealQuotient.Carrier (ideal f) → B := Quotient.lift (fun a : R => f a)
    (fun a b h => le_antisymm ((iff_le a b).2 h.1) ((iff_le b a).2 h.2))
  have hle (a b : IdealQuotient.Carrier (ideal f)) : g a ≤ g b ↔ a ≤ b := by
    induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b => exact iff_le a b
  exact ⟨⟨g, fun a b h => le_antisymm ((hle a b).1 h.le) ((hle b a).1 h.ge)⟩, hle _ _⟩

@[simp] theorem quotientEmbedding_mk (f : BoundedLatticeHom A B) (a : A) :
    quotientEmbedding f (IdealQuotient.mk (ideal f) a) = f a := rfl

end BooleanKernel
end
end Forcing
