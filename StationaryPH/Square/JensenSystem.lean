import StationaryPH.Square.Indescribability

namespace Square.Jensen
open Set FirstOrder Forcing Forcing.SetFormula
open Constructible (ordinal mem_ordinal)
universe u
noncomputable section

theorem ordinal_mem_of_lt {α β : Ordinal.{u}} (h : α < β) : ordinal α ∈ level β := by
  apply (ordinal_mem_level β α).2
  apply h.trans_le
  simpa only [one_mul] using mul_le_mul_right' (show (1 : Ordinal.{u}) ≤ Ordinal.omega0 from
    (by simpa using (Ordinal.nat_lt_omega0 1).le)) β

abbrev mark {α β : Ordinal.{u}} (h : α < β) : (level β).toSet := ⟨ordinal α,ordinal_mem_of_lt h⟩

private theorem ordinal_injective : Function.Injective ordinal.{u} :=
  fun _ _ h => by simpa only [Constructible.rank_ordinal] using congrArg ZFSet.rank h

/-- Shelah–Stanley, Proposition 6.1, (4), for the maps between the material J-levels. -/
theorem constructible_counterexample
    {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    (θ β : I → Ordinal.{u}) (mono : Monotone θ) (small : ∀ i, θ i < β i)
    (f : ∀ i j, i ≤ j → (level (β i)).toSet ↪ₑ[setLanguage] (level (β j)).toSet)
    [DirectedSystem (fun i => (level (β i)).toSet) (fun i j h => (f i j h).toEmbedding)]
    (upper : ∀ s : ℕ → I, ∃ i, ∀ n, s n ≤ i)
    (B : ZFSet.{u}) (hb : B ⊆ ordinal (⨆ i, θ i)) (bmem : ∀ i, B ∩ ordinal (θ i) ∈ level (β i))
    (fixed : ∀ i j (h : i ≤ j) (γ : Ordinal.{u}) (hγ : γ < θ i),
      (f i j h (mark (hγ.trans (small i)))).1 = ordinal γ)
    (tops : ∀ i j (h : i ≤ j), (f i j h (mark (small i))).1 = ordinal (θ j))
    (maps : ∀ i j (h : i ≤ j), (f i j h ⟨_,bmem i⟩).1 = B ∩ ordinal (θ j))
    (φ : predicateLanguage.Sentence) (i : I) (d : (level (β i)).toSet) (hd : d.1 ⊆ ordinal (θ i))
    (bad : ¬ (Point (level (θ i)) (B ∩ ordinal (θ i)) d.1 ⊨ φ)) :
    ∃ D ∈ Constructible.universeL, D ⊆ ordinal (⨆ j, θ j) ∧
      ¬ (Point (level (⨆ j, θ j)) B D ⊨ φ) := by
  let M (j : I) := Shrink.{u} (level (β j)).toSet
  let e (j : I) := equivShrink.{u} (level (β j)).toSet
  letI str (j : I) : setLanguage.Structure (M j) := (e j).inducedStructure
  let iso (j : I) : M j ≃[setLanguage] (level (β j)).toSet := (e j).inducedStructureEquiv.symm
  let F (j k : I) (h : j ≤ k) : M j ↪ₑ[setLanguage] M k :=
    (iso k).symm.toElementaryEmbedding.comp ((f j k h).comp (iso j).toElementaryEmbedding)
  have eq (j k : I) (h : j ≤ k) (x : M j) : iso k (F j k h x) = f j k h (iso j x) :=
    (iso k).apply_symm_apply _
  letI ds : DirectedSystem M (fun j k h => (F j k h).toEmbedding) := {
    map_self := fun {j} x => (iso j).injective <| (eq j j le_rfl x).trans (DirectedSystem.map_self' (fun j k h => (f j k h).toEmbedding) _)
    map_map := fun {k j i} hij hjk x => (iso k).injective <| by
      change iso k (F j k hjk (F i j hij x)) = iso k (F i k _ x)
      rw [eq,eq,eq]; exact DirectedSystem.map_map' (fun i j h => (f i j h).toEmbedding) _ _ _ }
  have mem (j : I) (x y : M j) : ElementaryLimit.mem x y ↔ (iso j x).1 ∈ (iso j y).1 :=
    ((iso j).map_rel MembershipSymbol.mem ![x,y]).symm
  let top (j : I) := (iso j).symm (mark (small j))
  let val (j : I) (γ : Iio (θ j)) := (iso j).symm (mark (γ.2.trans (small j)))
  have val_eq (j : I) (γ : Iio (θ j)) : (iso j (val j γ)).1 = ordinal γ.1 :=
    congrArg Subtype.val ((iso j).apply_symm_apply _)
  have top_eq (j : I) : (iso j (top j)).1 = ordinal (θ j) := congrArg Subtype.val ((iso j).apply_symm_apply _)
  let o : ElementaryLimit.Ordinals F θ := {
    mono := mono
    top := top
    val := val
    mem_top := fun j x => by
      rw [mem,top_eq,mem_ordinal]
      exact ⟨fun ⟨γ,hγ,he⟩ => ⟨⟨γ,hγ⟩,(iso j).injective (Subtype.ext ((val_eq _ _).trans he))⟩,
        fun ⟨γ,he⟩ => ⟨γ.1,γ.2,he ▸ (val_eq j γ).symm⟩⟩
    mem_val := fun j γ x => by
      rw [mem,val_eq,mem_ordinal]
      exact ⟨fun ⟨δ,hδ,he⟩ => ⟨⟨δ,hδ.trans γ.2⟩,hδ,(iso j).injective (Subtype.ext ((val_eq _ _).trans he))⟩,
        fun ⟨δ,hδ,he⟩ => ⟨δ.1,hδ,he ▸ (val_eq j δ).symm⟩⟩
    map_val := fun j k h γ => (iso k).injective <| Subtype.ext <| by
      rw [eq,val_eq]; change (f j k h (iso j ((iso j).symm _))).1 = _
      rw [(iso j).apply_symm_apply]; exact fixed j k h γ.1 γ.2
    map_top := fun j k h => (iso k).injective <| Subtype.ext <| by
      rw [eq,top_eq]; change (f j k h (iso j ((iso j).symm _))).1 = _
      rw [(iso j).apply_symm_apply]; exact tops j k h }
  let S : Set (Ordinal.{u}) := {γ | ordinal γ ∈ B}
  have bounded (γ : Ordinal.{u}) (hγ : γ ∈ S) : γ < ⨆ j, θ j := by
    obtain ⟨δ,hδ,e⟩ := mem_ordinal.1 (hb hγ)
    exact ordinal_injective e ▸ hδ
  let b (j : I) := (iso j).symm (⟨_,bmem j⟩ : (level (β j)).toSet)
  have b_eq (j : I) : (iso j (b j)).1 = B ∩ ordinal (θ j) := congrArg Subtype.val ((iso j).apply_symm_apply _)
  have bm (j : I) (x : M j) : ElementaryLimit.mem x (b j) ↔ ∃ γ, γ.1 ∈ S ∧ o.val j γ = x := by
    rw [mem,b_eq,ZFSet.mem_inter,mem_ordinal]
    constructor
    · rintro ⟨hx,γ,hγ,he⟩
      exact ⟨⟨γ,hγ⟩,show ordinal γ ∈ B from he.symm ▸ hx,(iso j).injective (Subtype.ext ((val_eq _ _).trans he))⟩
    · rintro ⟨γ,hγ,rfl⟩
      change (iso j (val j γ)).1 ∈ B ∧ _
      rw [val_eq]; exact ⟨hγ,γ.1,γ.2,rfl⟩
  have bc (j k : I) (h : j ≤ k) : F j k h (b j) = b k := (iso k).injective <| Subtype.ext <| by
    rw [eq,b_eq]; change (f j k h (iso j ((iso j).symm _))).1 = _
    rw [(iso j).apply_symm_apply]; exact maps j k h
  have sep : (ordinal (⨆ j, θ j)).sep (fun z => z.rank ∈ S) = B := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_sep]
    have he (hz : z ∈ ordinal (⨆ j, θ j)) : ordinal z.rank = z :=
      Constructible.ordinal_rank_eq ((Constructible.ordinal_isOrdinal _).mem hz)
    constructor
    · rintro ⟨hz,hS⟩
      change ordinal z.rank ∈ B at hS
      rwa [he hz] at hS
    · intro hz
      refine ⟨hb hz,?_⟩
      change ordinal z.rank ∈ B
      rwa [he (hb hz)]
  let d' := (iso i).symm d
  have d_eq : (iso i d').1 = d.1 := congrArg Subtype.val ((iso i).apply_symm_apply _)
  have bad' : ¬ (Relativize.sentence.{u} φ).eval ![level (θ i),(iso i (b i)).1,(iso i d').1] := by
    rw [b_eq,d_eq,Relativize.eval_sentence]; exact bad
  obtain ⟨D,hL,hsub,hfail⟩ := ElementaryLimit.witness_in_L F iso upper o S bounded b bm bc
    (Relativize.sentence.{u} φ) i (small i) (top_eq i) d' (d_eq ▸ hd) bad'
  rw [sep,Relativize.eval_sentence] at hfail
  exact ⟨D,hL,hsub,hfail⟩

end
end Square.Jensen
