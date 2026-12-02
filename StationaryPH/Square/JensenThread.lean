import StationaryPH.Square.JensenSystem
import StationaryPH.Square.ThreadOrderType

namespace Square
open Set Cardinal Extraction FirstOrder Forcing
open scoped Ordinal
universe u
noncomputable section

/-- The tree on Q with a < b exactly when a is a limit point of C_b. -/
structure CoherentSequence.Tree {K : Type u} [LinearOrder K] (C : CoherentSequence K) (Q : Set K) where
  val : K
  property : val ∈ Q

namespace CoherentSequence.Tree
variable {K : Type u} [LinearOrder K] {C : CoherentSequence K} {Q : Set K}

instance : PartialOrder (C.Tree Q) where
  le a b := a.val = b.val ∨ a.val < b.val ∧ Acc (C.row b.val) a.val
  le_refl _ := Or.inl rfl
  le_trans := by
    intro a b c hab hbc
    rcases hab with h | ⟨h,ha⟩
    · change a.val = c.val ∨ a.val < c.val ∧ Acc (C.row c.val) a.val
      rw [h]; exact hbc
    rcases hbc with k | ⟨k,hb⟩
    · change a.val = c.val ∨ a.val < c.val ∧ Acc (C.row c.val) a.val
      rw [← k]; exact Or.inr ⟨h,ha⟩
    rw [C.coherent k hb] at ha
    exact Or.inr ⟨h.trans k,ha.1,fun x hx => by
      obtain ⟨y,hy,hxy,hya⟩ := ha.2 x hx; exact ⟨y,hy.1,hxy,hya⟩⟩
  le_antisymm := by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ hab hba
    congr 1
    exact le_antisymm (hab.elim Eq.le (fun h => h.1.le)) (hba.elim Eq.le (fun h => h.1.le))

end CoherentSequence.Tree

namespace Jensen
open Constructible (ordinal)
variable {κ : Cardinal.{u}}
local notation "K" => κ.ord.toType
local notation "ord" => Ordinal.typein (α := K) (· < ·)

/-- The no-thread argument of Shelah–Stanley, Proposition 6.1. The maps are indexed
by the coherent tree on Q; every chain of the tree carries the commuting elementary
maps from Jensen's Lemma 6.4. -/
theorem no_thread_of_elementary_maps
    (hr : κ.IsRegular) (hu : ℵ₀ < κ) (C : CoherentSequence K) (A Q : Set K) (hA : IsClub A)
    (regressive : ∀ a ∈ A, a ∉ Q → typeLT (C.row a) < ord a)
    (β : C.Tree Q → Ordinal.{u}) (small : ∀ a, ord a.val < β a)
    (f : ∀ i j, i ≤ j → (level (β i)).toSet ↪ₑ[setLanguage] (level (β j)).toSet)
    [DirectedSystem (fun i => (level (β i)).toSet) (fun i j h => (f i j h).toEmbedding)]
    (B : ZFSet.{u}) (hB : B ⊆ ordinal κ.ord)
    (bmem : ∀ a : C.Tree Q, B ∩ ordinal (ord a.val) ∈ level (β a))
    (fixed : ∀ i j (h : i ≤ j) (γ : Ordinal.{u}) (hγ : γ < ord i.val),
      (f i j h (mark (hγ.trans (small i)))).1 = ordinal γ)
    (tops : ∀ i j (h : i ≤ j), (f i j h (mark (small i))).1 = ordinal (ord j.val))
    (maps : ∀ i j (h : i ≤ j), (f i j h ⟨_,bmem i⟩).1 = B ∩ ordinal (ord j.val))
    (φ : predicateLanguage.Sentence)
    (global : ∀ D ∈ Constructible.universeL, D ⊆ ordinal κ.ord → Point (level κ.ord) B D ⊨ φ)
    (localFailure : ∀ i : C.Tree Q, ∃ d : (level (β i)).toSet, d.1 ⊆ ordinal (ord i.val) ∧
      ¬ (Point (level (ord i.val)) (B ∩ ordinal (ord i.val)) d.1 ⊨ φ)) :
    ¬ ∃ T, IsThread C T := by
  rintro ⟨T,thr⟩
  obtain ⟨X,hQ,hX,chain⟩ := thr.chain_of_regressive_off hr hu hA regressive
  let θ (a : X) := ord a.1
  let ix (a : X) : C.Tree Q := ⟨a.1,hQ a.2⟩
  have mono : Monotone ix := fun a b h => h.lt_or_eq.elim (fun h => Or.inr ⟨h,chain _ a.2 _ b.2 h⟩) (fun e => Or.inl (congrArg Subtype.val e))
  have ordr : Monotone θ := fun _ _ h => (Ordinal.typein_le_typein' _).2 h
  let F (i j : X) (h : i ≤ j) := f (ix i) (ix j) (mono h)
  letI ds : DirectedSystem (fun i => (level (β (ix i))).toSet) (fun i j h => (F i j h).toEmbedding) := {
    map_self := fun {_} x => DirectedSystem.map_self' (fun j k h => (f j k h).toEmbedding) x
    map_map := fun {_ _ _} h t x => DirectedSystem.map_map' (fun j k h => (f j k h).toEmbedding) (mono h) (mono t) x }
  have upper (v : ℕ → X) : ∃ i, ∀ n, v n ≤ i := by
    letI : Countable (Set.range fun n => (v n).1) := Set.countable_range _
    have hc : #(Set.range fun n => (v n).1) < κ := Cardinal.mk_le_aleph0.trans_lt hu
    obtain ⟨b,hb⟩ := exists_strict_bound hr hc
    obtain ⟨a,ha,hab⟩ := hX.unbounded b
    exact ⟨⟨a,ha⟩,fun n => ((hb _ ⟨n,rfl⟩).trans hab).le⟩
  have sup : (⨆ i, θ i) = κ.ord := by
    apply le_antisymm
    · exact Ordinal.iSup_le fun i => (Ordinal.typein_lt_self i.1).le
    · apply le_of_forall_lt
      intro γ hγ
      obtain ⟨a,ha⟩ := Ordinal.typein_surj (α := K) (· < ·) (by simpa only [Ordinal.type_toType] using hγ)
      obtain ⟨b,hb,hab⟩ := hX.unbounded a
      exact ha ▸ ((Ordinal.typein_lt_typein _).2 hab).trans_le (Ordinal.le_iSup θ ⟨b,hb⟩)
  haveI : Infinite K := infinite_iff.2 (by simpa only [mk_ord_toType] using hu.le)
  obtain ⟨a,ha,_⟩ := hX.unbounded (Classical.arbitrary K)
  let i : X := ⟨a,ha⟩
  haveI : Nonempty X := ⟨i⟩
  obtain ⟨d,hd,fail⟩ := localFailure (ix i)
  have H := constructible_counterexample θ (fun j => β (ix j)) ordr (fun j => small (ix j)) F upper B
    (sup.symm ▸ hB) (fun j => bmem (ix j)) (fun j k h => fixed _ _ (mono h))
    (fun j k h => tops _ _ (mono h)) (fun j k h => maps _ _ (mono h)) φ i d hd fail
  rw [sup] at H
  obtain ⟨D,hL,hsub,bad⟩ := H
  exact bad (global D hL hsub)

end Jensen
end
end Square
