import StationaryPH.Levy.NoNewSubsets
import StationaryPH.Levy.SmallPreservationWeakCompact
import StationaryPH.Levy.ColoringFormula
import StationaryPH.CommonNeighborsPH
import StationaryPH.Partition.CountableProduct

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {P : Type u} [Preorder P] [OrderTop P] {w : P → ZFSet.{u}} {G : Set P}
variable {κ ν μ Λ : Cardinal.{u}}

/-- An internally <μ-closed forcing adds no small subsets of a ground set. -/
theorem small_subset_of_closed_extension (v : ZFCMinus V) (p : PosetIn V w) (hw : Function.Injective w)
    (gen : GenericOver V w G) (closed : InternallyClosed V w μ) (hm : ordinalSet μ ∈ V)
    (universe_eq : extension V w G = Set.univ) {a x : ZFSet.{u}} (ha : a ∈ V)
    (sub : x ⊆ a) (hs : size x < μ) : x ∈ V := by
  apply small_subset_of_noNewSequences v _ ha sub hs
  intro δ hd f b hb hf
  exact p.sequence_mem_of_internallyClosed v hw gen closed hm δ hd f b hb hf (universe_eq.symm ▸ trivial)

private theorem subsetCode_sub (S : Set κ.ord.toType) : subsetCode (vertex κ) S ⊆ ordinalSet κ := by
  intro z hz; obtain ⟨i,_,rfl⟩ := mem_subsetCode.1 hz; exact ZFSet.mem_range.2 ⟨i,rfl⟩

/-- The intermediate model contains every graph of a coloring of pairs from κ after a <μ-closed collapse. -/
theorem coloring_mem_of_small_subsets (v : ZFCMinus V) (hinf : ℵ₀ ≤ κ) (hκ : ordinalSet κ ∈ V)
    (hsmall : ∀ {a x : ZFSet.{u}}, a ∈ V → x ⊆ a → size x ≤ κ → x ∈ V)
    {σ : Cardinal.{u}} (hl : σ < κ) (c : PairColoring κ.ord.toType σ.ord.toType) :
    Coding.coloringGraphWith (vertex κ) (vertex σ) c ∈ V := by
  let K := κ.ord.toType
  let pair (p : K × K) : ZFSet.{u} := {vertex κ p.1,vertex κ p.2}
  have t : Term V (prodCode (vertex κ) (vertex κ)) pair := by
    simpa only [pair,prodCode,firstCoord_pair,secondCoord_pair] using
      (Term.upair (Term.first (Term.input (W := V) (v := prodCode (vertex κ) (vertex κ)))) (Term.second .input))
  have dom : ZFSet.range (prodCode (vertex κ) (vertex κ)) ∈ V := by rw [range_prodCode]; exact v.prod_mem hκ hκ
  let A := ZFSet.prod (ZFSet.range pair) (ordinalSet κ)
  have small : size A ≤ κ := by
    apply (size_product_le _ _).trans
    rw [size_ordinalSet]
    have hs : size (ZFSet.range pair) ≤ κ := (card_range_le pair).trans (by simp only [K,mk_prod,lift_id,mk_ord_toType,mul_eq_self hinf]; rfl)
    exact (mul_le_mul_right' hs κ).trans (mul_eq_self hinf).le
  let C := Coding.coloringGraphWith (vertex κ) (vertex σ) c
  have sub : C ⊆ A := by
    intro z hz
    obtain ⟨a,rfl⟩ := ZFSet.mem_range.1 hz
    rcases Finset.card_eq_two.mp (pairEquivFinset _ a).2 with ⟨i,j,_,he⟩
    apply ZFSet.pair_mem_prod.2
    refine ⟨ZFSet.mem_range.2 ⟨(i,j),?_⟩,?_⟩
    · change pair (i,j) = finCode (vertex κ) (pairEquivFinset _ a).1
      rw [he,Coding.finCode_pair]
    · let e := Ordinal.principalSegToType (ord_lt_ord.2 hl)
      exact ZFSet.mem_range.2 ⟨e (c a),ordinalValue_principal e (c a)⟩
  exact hsmall (v.prod_mem (v.termImage_mem dom t) hκ) sub ((size_mono sub).trans small)

/-- If all subsets of κ are in V, the material power set in V has cardinality 2^κ. -/
theorem size_powerIn_eq_two_power (h : ∀ S : Set κ.ord.toType, subsetCode (vertex κ) S ∈ V) :
    size (powerIn V (ordinalSet κ)) = 2 ^ κ := by
  apply le_antisymm ((size_mono (fun z hz => (ZFSet.mem_sep.1 hz).1)).trans
    ((size_powerset_le _).trans_eq (by rw [size_ordinalSet])))
  let f (S : Set κ.ord.toType) : (powerIn V (ordinalSet κ)).toSet :=
    ⟨_,mem_powerIn.2 ⟨subsetCode_sub S,h S⟩⟩
  have inj : Function.Injective f := by
    intro a b he
    have eq : subsetCode (vertex κ) a = subsetCode (vertex κ) b := congrArg Subtype.val he
    ext x
    rw [← val_mem_subsetCode (v := vertex κ) ordinalValue_injective,eq,val_mem_subsetCode ordinalValue_injective]
  simpa only [mk_set,mk_ord_toType] using mk_le_of_injective ((equivShrink _).injective.comp inj)

/-- The first collapse gives the stationary pattern whenever the intermediate extension contains the required sets. -/
theorem pattern_in_intermediate_extension (v : ZFCMinus V) (pw : HasPowerSet V) (R : WeaklyCompactIn V κ)
    (hk : κ.IsRegular) (hn : ν.IsRegular) (hlt : ν < κ) (hσ : ℵ₀ ≤ Λ) (hl : Λ < ν) :
    let D := collapse v ν (aleph0_pos.trans_le hn.1) (ordinalSet ν) (ordinalSet κ)
    ∀ (G : Set D.Condition), GenericOver V D.code G →
      HasOrdinalSequences (extension V D.code G) ν κ →
      (∀ S : Set κ.ord.toType, IsClub S → subsetCode (vertex κ) S ∈ extension V D.code G) →
      ∀ c : PairColoring κ.ord.toType Λ.ord.toType,
      Coding.coloringGraphWith (vertex κ) (vertex Λ) c ∈ extension V D.code G →
      ∃ (B : Set κ.ord.toType) (i : Λ.ord.toType), StationaryPattern c i B := by
  intro D G gen seq clubs c hc
  have hv := ordinalSequences_of_extension v pw hn hlt R.mem G gen seq
  have same : groundPoset ν κ hn.1 = D := by
    change (Poset.mk _ _ : Poset) = Poset.mk _ _
    rw [Poset.mk.injEq]; exact ground_eq_internal v hv R.mem hlt
  have H := pattern_of_ground_sequences v pw R hk hn hσ hl hlt hv
  change ∀ G, GenericOver V (groundPoset ν κ hn.1).code G →
    (∀ C : Set κ.ord.toType, IsClub C → subsetCode (vertex κ) C ∈ extension V (groundPoset ν κ hn.1).code G) →
    ∀ c : PairColoring κ.ord.toType Λ.ord.toType,
      Coding.coloringGraphWith (vertex κ) (vertex Λ) c ∈ extension V (groundPoset ν κ hn.1).code G →
      ∃ (B : Set κ.ord.toType) (i : Λ.ord.toType), StationaryPattern c i B at H
  rw [same] at H
  exact H G gen clubs c hc


/-- ZFC minus Power Set in the generic extension by the collapse in V. -/
theorem collapseExtensionModel (v : ZFCMinus V) (pw : HasPowerSet V) (hn : ℵ₀ ≤ ν)
    (hlt : ν < κ) (hκ : ordinalSet κ ∈ V) :
    let D := collapse v ν (aleph0_pos.trans_le hn) (ordinalSet ν) (ordinalSet κ)
    ∀ (G : Set D.Condition), GenericOver V D.code G → ZFCMinus (extension V D.code G) := by
  intro D G gen
  have hv := v.transitive hκ (mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal ν) ((size_ordinalSet ν).trans_lt hlt))
  exact (D.posetIn v (carrier_mem v pw hv hv hκ)).extension_zfc v D.code_injective gen

private theorem ph_colors {K : Type u} [Preorder K] {A B : Type*} (e : A ≃ B)
    (h : Partition.PH K 1 A) : Partition.PH K 1 B := by
  intro c
  obtain ⟨F,hF,i,hi⟩ := h (e.symm ∘ c)
  exact ⟨F,hF,e i,fun f => e.symm.injective ((hi f).trans (e.symm_apply_apply i).symm)⟩

/-- Corollary 8.4 in the ambient generic extension V[G][H] of the two indicated collapses. -/
theorem corollary_8_4 (v : ZFCMinus V) (pw : HasPowerSet V) (R : WeaklyCompactIn V κ)
    (S : WeaklyCompactIn V Λ) (hn : ν.IsRegular) (hm : μ.IsRegular) (hu : ℵ₀ < ν)
    (hnk : ν < κ) (hkm : κ < μ) (hml : μ < Λ) (hpow : size (powerIn V (ordinalSet κ)) < μ) :
    let D := collapse v ν (aleph0_pos.trans_le hn.1) (ordinalSet ν) (ordinalSet κ)
    ∀ (G : Set D.Condition) (g : GenericOver V D.code G),
      let W := extension V D.code G
      let wm := collapseExtensionModel v pw hn.1 hnk R.mem G g
      let E := collapse wm μ (aleph0_pos.trans_le hm.1) (ordinalSet μ) (ordinalSet Λ)
      ∀ (H : Set E.Condition), GenericOver W E.code H → extension W E.code H = Set.univ →
        κ = Order.succ ν ∧ Λ = Order.succ μ ∧ 2 ^ κ = size (powerIn V (ordinalSet κ)) ∧
        ∀ (T : Type u) [Preorder T] [Nonempty T] [IsDirected T (· ≤ ·)],
          Partition.TukeyLE T ((Order.succ ν).ord.toType × (Order.succ μ).ord.toType) → Partition.PH T 1 ℕ := by
  intro D G g W wm E H gen universe_eq
  have nV := v.transitive R.mem (mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal ν) ((size_ordinalSet ν).trans_lt hnk))
  have dV : D.carrier ∈ V := carrier_mem v pw nV nV R.mem
  let p := D.posetIn v dV
  have ground := ground_subset_extension v (p.conditions ⊤) (g.top_mem p)
  have kW : ordinalSet κ ∈ W := ground R.mem
  have lW : ordinalSet Λ ∈ W := ground S.mem
  have mW := wm.transitive lW (mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal μ) ((size_ordinalSet μ).trans_lt hml))
  have wp := extension_powerSet v pw p D.code_injective g
  have eW : E.carrier ∈ W := carrier_mem wm wp mW mW lW
  let q := E.posetIn wm eW
  have succ₁ := successor_in_extension v hn.1 hnk R.mem dV G g
  have succ₂ := successor_in_extension wm hm.1 hml lW eW H gen
  have ksucc := eq_succ_of_collapsed wm.transitive hnk kW succ₁.2.2.2
  have lsucc := eq_succ_of_collapsed (q.extension_zfc wm E.code_injective gen).transitive hml succ₂.2.1.1 succ₂.2.2.2
  have rk : κ.IsRegular := ksucc ▸ isRegular_succ hn.1
  have rl : Λ.IsRegular := lsucc ▸ isRegular_succ hm.1
  obtain ⟨SW,power⟩ := smallCollapse_preservation v pw S R.mem R.strongLimit rk rl hn.1 hnk (hkm.trans hml) G g
  have closed := internallyClosed wm hm (ordinalSet μ) (ordinalSet Λ)
  have small {a x : ZFSet.{u}} (ha : a ∈ W) (hx : x ⊆ a) (hs : size x ≤ κ) : x ∈ W :=
    small_subset_of_closed_extension wm q E.code_injective gen closed mW universe_eq ha hx (hs.trans_lt hkm)
  have sets (A : Set κ.ord.toType) : subsetCode (vertex κ) A ∈ W := small kW (subsetCode_sub A)
    ((size_mono (subsetCode_sub A)).trans_eq (size_ordinalSet κ))
  have two := (size_powerIn_eq_two_power sets).symm.trans power
  have seq : HasOrdinalSequences W ν κ := fun δ hd f => q.sequence_mem_of_internallyClosed wm E.code_injective gen
    closed mW δ (hd.trans (ord_lt_ord.2 (hnk.trans hkm))) (vertex κ ∘ f) (ordinalSet κ) kW
    (fun i => ZFSet.mem_range.2 ⟨f i,rfl⟩) (universe_eq.symm ▸ trivial)
  have ph₁ := Partition.ph_one_of_stationary_pattern rk (hu.trans hnk) (fun c =>
    pattern_in_intermediate_extension v pw R rk hn hnk le_rfl hu G g seq (fun C _ => sets C) c
      (coloring_mem_of_small_subsets wm rk.1 kW small (hu.trans hnk) c))
  let e : (ℵ₀ : Cardinal.{u}).ord.toType ≃ ℕ :=
    (Cardinal.eq.mp (show #(ℵ₀ : Cardinal.{u}).ord.toType = #(ULift.{u} ℕ) by simp)).some.trans Equiv.ulift
  have ph₂ := Partition.ph_one_of_stationary_pattern rl (hu.trans (hnk.trans (hkm.trans hml)))
    ((theorem_1_1_in_generic_extension wm wp SW hm (hu.trans (hnk.trans hkm)) hml H gen universe_eq).2
      (2 ^ κ) (rk.1.trans (cantor κ).le) (two.trans_lt hpow))
  let f : ((2 : Cardinal.{u}) ^ κ).ord.toType ≃ Set κ.ord.toType := (Cardinal.eq.1 (by simp)).some
  have product := Partition.ph_one_prod (show ℵ₀ ≤ #κ.ord.toType by simpa using rk.1) (ph_colors e ph₁) (ph_colors f ph₂)
  refine ⟨ksucc,lsucc,two,?_⟩
  intro T _ _ _ ht
  letI : Infinite κ.ord.toType := Cardinal.infinite_iff.mpr (by simpa using rk.1)
  letI : Infinite Λ.ord.toType := Cardinal.infinite_iff.mpr (by simpa using rl.1)
  rw [← ksucc,← lsucc] at ht
  exact Partition.ph_of_tukey ht product

end
end Levy
