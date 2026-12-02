import StationaryPH.Levy.Preparation
import Mathlib.Tactic.NormNum

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {ν κ μ Λ : Cardinal.{u}}

theorem ordinal_mem_below (v : ZFCMinus V) (h : ordinalSet Λ ∈ V) (hlt : κ < Λ) : ordinalSet κ ∈ V :=
  v.transitive h (mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal κ) ((size_ordinalSet _).trans_lt hlt))

private theorem collapse_successor (v : ZFCMinus V) (pw : HasPowerSet V) (hn : ℵ₀ ≤ ν)
    (hlt : ν < κ) (hk : ordinalSet κ ∈ V) :
    let D := collapse v ν (aleph0_pos.trans_le hn) (ordinalSet ν) (ordinalSet κ)
    ∀ (G : Set D.Condition), GenericOver V D.code G → κ = Order.succ ν := by
  intro D G gen
  have nV := ordinal_mem_below v hk hlt
  have hp : D.carrier ∈ V := carrier_mem v pw nV nV hk
  have H := successor_in_extension v hn hlt hk hp G gen
  exact eq_succ_of_collapsed (collapseExtensionModel v pw hn hlt hk G gen).transitive hlt H.2.1.1 H.2.2.2

/-- The three successive generic extensions in the last assertion of Corollary 8.4. -/
def InPreparedExtension (v : ZFCMinus V) (pw : HasPowerSet V) (kV : ordinalSet κ ∈ V)
    (dV : ordinalSet (Order.succ κ) ∈ V) (hn : ℵ₀ ≤ ν) (hm : ℵ₀ ≤ μ) (hnk : ν < κ)
    (φ : Prop) : Prop :=
  let hk := hn.trans hnk.le
  let D := preparation v κ hk
  ∀ (G : Set D.Condition) (g : GenericOver V D.code G),
    let W := extension V D.code G
    let wm := preparation_model v pw hk kV dV G g
    let wp := preparation_powers v pw hk kV dV G g
    let kW := preparation_ground v pw hk kV dV G g kV
    let E := collapse wm ν (aleph0_pos.trans_le hn) (ordinalSet ν) (ordinalSet κ)
    ∀ (H : Set E.Condition) (h : GenericOver W E.code H),
      let U := extension W E.code H
      let um := collapseExtensionModel wm wp hn hnk kW H h
      let F := collapse um μ (aleph0_pos.trans_le hm) (ordinalSet μ) (ordinalSet Λ)
      ∀ (J : Set F.Condition), GenericOver U F.code J → extension U F.code J = Set.univ →
        φ

theorem InPreparedExtension.mono {v : ZFCMinus V} {pw : HasPowerSet V} {kV : ordinalSet κ ∈ V}
    {dV : ordinalSet (Order.succ κ) ∈ V} {hn : ℵ₀ ≤ ν} {hm : ℵ₀ ≤ μ} {hnk : ν < κ} {φ ψ : Prop}
    (h : InPreparedExtension (Λ := Λ) v pw kV dV hn hm hnk φ) (hp : φ → ψ) :
    InPreparedExtension (Λ := Λ) v pw kV dV hn hm hnk ψ := by
  intro G g W wm wp kW E H hg U um F J j he
  exact hp (h G g H hg J j he)

/-- The partition hypothesis below the product of the two successor cardinals. -/
def PreparedProduct (v : ZFCMinus V) (pw : HasPowerSet V) (kV : ordinalSet κ ∈ V)
    (dV : ordinalSet (Order.succ κ) ∈ V) (hn : ℵ₀ ≤ ν) (hm : ℵ₀ ≤ μ) (hnk : ν < κ)
    (A B : Cardinal.{u}) : Prop :=
  InPreparedExtension (Λ := Λ) v pw kV dV hn hm hnk
    (κ = A ∧ Λ = B ∧ 2 ^ κ = Order.succ κ ∧
        ∀ (T : Type u) [Preorder T] [Nonempty T] [IsDirected T (· ≤ ·)],
          Partition.TukeyLE T (A.ord.toType × B.ord.toType) → Partition.PH T 1 ℕ)

/-- The preparatory collapse removes the hypothesis on the ground value of 2^κ in Corollary 8.4. -/
theorem corollary_8_4_after_preparation (v : ZFCMinus V) (pw : HasPowerSet V) (R : WeaklyCompactIn V κ)
    (S : WeaklyCompactIn V Λ) (hn : ν.IsRegular) (hm : μ.IsRegular) (hu : ℵ₀ < ν)
    (hnk : ν < κ) (hδ : Order.succ κ < Λ) (hml : μ < Λ) (gap : Order.succ (Order.succ ν) < μ) :
    PreparedProduct (Λ := Λ) v pw R.mem (ordinal_mem_below v S.mem hδ) hn.1 hm.1 hnk (Order.succ ν) (Order.succ μ) := by
  intro G g W wm wp kW E H h U um F J j universe_eq
  have hk := hn.1.trans hnk.le
  have dv := ordinal_mem_below v S.mem hδ
  have lW := preparation_ground v pw hk R.mem dv G g S.mem
  have nW := ordinal_mem_below wm kW hnk
  have p := E.posetIn wm (carrier_mem wm wp nW nW kW)
  have up := extension_powerSet wm wp p E.code_injective h
  have lU := ground_subset_extension wm (p.conditions ⊤) (h.top_mem p) lW
  have ks := collapse_successor wm wp hn.1 hnk kW H h
  have ls := collapse_successor um up hm.1 hml lU J j
  have rl : Λ.IsRegular := ls ▸ isRegular_succ hm.1
  obtain ⟨RW,SW,power⟩ := preparation_preservation v pw R S hk hδ rl G g
  have gap' : Order.succ κ < μ := ks.symm ▸ gap
  obtain ⟨ks',ls',two,ph⟩ := corollary_8_4 wm wp RW SW hn hm hu hnk ((Order.lt_succ κ).trans gap') hml
    (power.trans_lt gap') H h J j universe_eq
  exact ⟨ks',ls',le_antisymm (two.trans_le power) (Order.succ_le_of_lt (cantor κ)),ph⟩

private theorem aleph_nat_succ (a : ℕ) : ℵ_ (a.succ : Ordinal.{u}) = Order.succ (ℵ_ (a : Ordinal.{u})) := by
  rw [Ordinal.natCast_succ,aleph_succ]

theorem aleph_nat_regular (a : ℕ) : (ℵ_ (a : Ordinal.{u})).IsRegular := by
  cases a with
  | zero => simpa using isRegular_aleph0.{u}
  | succ n => rw [Ordinal.natCast_succ]; exact isRegular_aleph_succ _

/-- The finite aleph indices of Corollary 8.4, for 2 ≤ a and a+3 ≤ b. -/
theorem corollary_8_4_aleph (a b : ℕ) (ha : 2 ≤ a) (hb : a + 3 ≤ b)
    (v : ZFCMinus V) (pw : HasPowerSet V) (R : WeaklyCompactIn V κ) (S : WeaklyCompactIn V Λ)
    (hnk : ℵ_ ((a-1 : ℕ) : Ordinal.{u}) < κ) (hδ : Order.succ κ < Λ)
    (hml : ℵ_ ((b-1 : ℕ) : Ordinal.{u}) < Λ) :
    PreparedProduct (Λ := Λ) v pw R.mem (ordinal_mem_below v S.mem hδ)
      (aleph0_le_aleph ((a-1 : ℕ) : Ordinal.{u})) (aleph0_le_aleph ((b-1 : ℕ) : Ordinal.{u}))
      hnk (ℵ_ (a : Ordinal.{u})) (ℵ_ (b : Ordinal.{u})) := by
  have ha' : (a-1).succ = a := by omega
  have hb' : (b-1).succ = b := by omega
  have sa := aleph_nat_succ.{u} (a-1)
  have sb := aleph_nat_succ.{u} (b-1)
  rw [ha'] at sa
  rw [hb'] at sb
  rw [sa,sb]
  apply corollary_8_4_after_preparation v pw R S (aleph_nat_regular _) (aleph_nat_regular _) _ hnk hδ hml
  · rw [← sa,← aleph_nat_succ]; apply aleph_lt_aleph.2; exact_mod_cast (show a.succ < b-1 by omega)
  · rw [← aleph_zero]; apply aleph_lt_aleph.2; exact_mod_cast (show 0 < a-1 by omega)


/-- Corollary 8.5, the upper bound for the product of ℵ₂ and ℵ₅. -/
theorem corollary_8_5_upper (v : ZFCMinus V) (pw : HasPowerSet V) (R : WeaklyCompactIn V κ)
    (S : WeaklyCompactIn V Λ) (hk : ℵ₁ < κ) (hδ : Order.succ κ < Λ) (hl : ℵ_ 4 < Λ) :
    InPreparedExtension (Λ := Λ) v pw R.mem (ordinal_mem_below v S.mem hδ) (aleph0_le_aleph 1)
      (aleph0_le_aleph 4) hk (Partition.PH ((ℵ_ 2 : Cardinal.{u}).ord.toType × (ℵ_ 5 : Cardinal.{u}).ord.toType) 1 ℕ) := by
  have hk' : ℵ_ ((2-1 : ℕ) : Ordinal.{u}) < κ := by norm_num; exact hk
  have hl' : ℵ_ ((5-1 : ℕ) : Ordinal.{u}) < Λ := by norm_num; exact hl
  have H : PreparedProduct (Λ := Λ) v pw R.mem (ordinal_mem_below v S.mem hδ) (aleph0_le_aleph 1)
      (aleph0_le_aleph 4) hk (ℵ_ 2) (ℵ_ 5) := by
    convert corollary_8_4_aleph 2 5 (by decide) (by decide) v pw R S hk' hδ hl' using 1
    norm_num
  apply InPreparedExtension.mono (ψ := Partition.PH ((ℵ_ 2 : Cardinal.{u}).ord.toType × (ℵ_ 5 : Cardinal.{u}).ord.toType) 1 ℕ) H
  rintro ⟨_,_,_,ph⟩
  letI (o : Ordinal.{u}) : Infinite (ℵ_ o).ord.toType := Cardinal.infinite_iff.mpr (by simpa using aleph0_le_aleph o)
  exact ph _ ⟨id,fun q => ⟨q,fun _ h => h⟩⟩

end
end Levy

namespace Partition
open Cardinal
universe u v w

/-- The two Tukey reductions in the converse direction of Corollary 8.5. -/
theorem ph_product_coordinates {K : Type u} {L : Type v} [Preorder K] [Preorder L] [Nonempty K] [Nonempty L]
    [IsDirected K (· ≤ ·)] [IsDirected L (· ≤ ·)] {n : ℕ} {C : Type w}
    (h : PH (K × L) n C) : PH K n C ∧ PH L n C := by
  have left : TukeyLE K (K × L) := ⟨fun x => (x,Classical.ofNonempty),fun p => ⟨p.1,fun _ hx => hx.1⟩⟩
  have right : TukeyLE L (K × L) := ⟨fun x => (Classical.ofNonempty,x),fun p => ⟨p.2,fun _ hx => hx.2⟩⟩
  letI : IsDirected (K × L) (· ≤ ·) := ⟨fun x y => by
    obtain ⟨k,hk,hl⟩ := directed_of (· ≤ ·) x.1 y.1
    obtain ⟨l,hk',hl'⟩ := directed_of (· ≤ ·) x.2 y.2
    exact ⟨(k,l),⟨hk,hk'⟩,⟨hl,hl'⟩⟩⟩
  exact ⟨ph_of_tukey left h,ph_of_tukey right h⟩

/-- The coordinate partition hypotheses for ℵ₂ and ℵ₅ in Corollary 8.5. -/
theorem corollary_8_5_coordinates (h : PH ((ℵ_ 2 : Cardinal.{u}).ord.toType × (ℵ_ 5 : Cardinal.{u}).ord.toType) 1 ℕ) :
    PH (ℵ_ 2 : Cardinal.{u}).ord.toType 1 ℕ ∧ PH (ℵ_ 5 : Cardinal.{u}).ord.toType 1 ℕ := by
  haveI (o : Ordinal.{u}) : Infinite (ℵ_ o).ord.toType := Cardinal.infinite_iff.mpr (by simpa using aleph0_le_aleph o)
  exact ph_product_coordinates h

end Partition
