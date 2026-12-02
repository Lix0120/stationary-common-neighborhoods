import StationaryPH.Levy.ProductExtension

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {P : Type u} [Preorder P] [OrderTop P]
variable {w : P → ZFSet.{u}} {G : Set P} {μ κ Λ : Cardinal.{u}}

/-- Closure below μ preserves the subsets of each ground set of size less than μ. -/
theorem powerIn_closed_extension (v : ZFCMinus V) (p : PosetIn V w) (hw : Function.Injective w)
    (gen : GenericOver V w G) (cl : InternallyClosed V w μ) (hm : ordinalSet μ ∈ V)
    {a : ZFSet.{u}} (ha : a ∈ V) (hs : size a < μ) :
    powerIn (extension V w G) a = powerIn V a := by
  have ground := ground_subset_extension v (p.conditions ⊤) (gen.top_mem p)
  apply ZFSet.ext; intro x; rw [mem_powerIn,mem_powerIn]
  refine and_congr_right fun hsub => ⟨fun hx => ?_,fun hx => ground hx⟩
  apply mem_of_small_enumerations (p.extension_zfc v hw gen) v hx ((size_mono hsub).trans_lt hs)
  exact fun δ hd f hf => p.sequence_mem_of_internallyClosed v hw gen cl hm δ hd f a ha (fun i => hsub (hf i))

private theorem transport_inclusion {A B C : Set ZFSet.{u}} (e : B = C)
    (i : A ↪ₑ[setLanguage] B) (h : ∀ x, (i x).1 = x.1) : ∃ j : A ↪ₑ[setLanguage] C, ∀ x, (j x).1 = x.1 := by
  subst C; exact ⟨i,h⟩

/-- A forcing closed below μ preserves the weak compactness of κ for κ < μ. -/
theorem WeaklyCompactIn.closed_extension (R : WeaklyCompactIn V κ) (v : ZFCMinus V)
    (p : PosetIn V w) (hw : Function.Injective w) (gen : GenericOver V w G)
    (cl : InternallyClosed V w μ) (hm : ordinalSet μ ∈ V) (hk : ℵ₀ ≤ κ) (hlt : κ < μ) :
    WeaklyCompactIn (extension V w G) κ := by
  let W := extension V w G
  have ground := ground_subset_extension v (p.conditions ⊤) (gen.top_mem p)
  have wm := p.extension_zfc v hw gen
  have same {a : ZFSet.{u}} (ha : a ∈ V) (hs : size a < μ) := powerIn_closed_extension v p hw gen cl hm ha hs
  have sp := same R.mem ((size_ordinalSet κ).trans_lt hlt)
  have ss : SameSubsets (vertex κ) V W := by
    intro S
    have sub : subsetCode (vertex κ) S ⊆ ordinalSet κ := by
      intro z hz; obtain ⟨i,_,rfl⟩ := mem_subsetCode.1 hz; exact ZFSet.mem_range.2 ⟨i,rfl⟩
    exact ⟨fun h => ground h,fun h => (mem_powerIn.1 (sp ▸ mem_powerIn.2 ⟨sub,h⟩)).2⟩
  have eqH : hereditarySets V κ.ord.toType = hereditarySets W κ.ord.toType := Set.ext <|
    same_hereditary (v := vertex κ) v.separationReplacement wm.separationReplacement
      (v.collapseClosed (vertex κ) ordinalValue_injective) (wm.collapseClosed (vertex κ) ordinalValue_injective)
      ordinalValue_injective (OrdinalPairing.pairing hk).toEquiv (OrdinalPairing.graph_mem v hk R.mem)
      (OrdinalPairing.graph_mem wm hk (ground R.mem)) ss
  refine ⟨ground R.mem,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,r,hr,hs⟩ := R.strongLimit a ha
    exact ⟨b,hb,r,ground hr,(same (v.transitive R.mem ha) ((size_lt_of_mem ha).trans hlt)).symm ▸ hs⟩
  · intro x hx
    obtain ⟨B,hB⟩ := R.models x (eqH.symm ▸ hx)
    obtain ⟨inc,hi⟩ := transport_inclusion eqH B.inclusion B.inclusion_val
    obtain ⟨i,hi'⟩ := B.cardinality
    obtain ⟨u,hu,huS⟩ := B.ultrafilter_mem
    let B' : WeakCompactModel W κ := {
      carrier := B.carrier, mem_ground := ground B.mem_ground, cardinality := ⟨i,ground hi'⟩,
      model := B.model, kappa_mem := B.kappa_mem, inclusion := inc, inclusion_val := hi,
      closed := fun δ hd f hf hgraph => B.closed δ hd f hf (p.sequence_mem_of_internallyClosed v hw gen cl hm δ
        (hd.trans (ord_lt_ord.2 hlt)) f B.carrier B.mem_ground hf hgraph),
      U := B.U, ultrafilter_mem := ⟨u,ground hu,huS⟩, complete := B.complete }
    exact ⟨B',hB⟩

/-- The preparatory forcing Coll(κ⁺,P(κ)ᵛ) of Corollary 8.4. -/
def preparation (v : ZFCMinus V) (κ : Cardinal.{u}) (hk : ℵ₀ ≤ κ) :=
  collapse v (Order.succ κ) (aleph0_pos.trans_le (hk.trans (Order.le_succ κ))) ∅ {powerIn V (ordinalSet κ)}

/-- After the preparatory collapse, the ground power set is unchanged and has size at most κ⁺. -/
theorem preparation_power (v : ZFCMinus V) (pw : HasPowerSet V) (hk : ℵ₀ ≤ κ)
    (hV : ordinalSet κ ∈ V) (dV : ordinalSet (Order.succ κ) ∈ V) :
    let D := preparation v κ hk
    ∀ (G : Set D.Condition), GenericOver V D.code G →
      powerIn (extension V D.code G) (ordinalSet κ) = powerIn V (ordinalSet κ) ∧
      size (powerIn V (ordinalSet κ)) ≤ Order.succ κ := by
  intro D G gen
  have ps := pw _ hV
  have hh : ({powerIn V (ordinalSet κ)} : ZFSet.{u}) ∈ V := by simpa only [ZFSet.pair_eq_singleton] using v.pair_mem ps ps
  have hp : D.carrier ∈ V := carrier_mem v pw dV v.empty_mem hh
  have sur := genericSurjection v (hk.trans (Order.le_succ κ)) hp dV hh gen (ZFSet.mem_singleton.2 rfl)
    (ZFSet.not_mem_empty _) ⟨∅,mem_powerIn.2 ⟨ZFSet.empty_subset _,v.empty_mem⟩⟩
  obtain ⟨r,_,hr⟩ := sur
  have h : Surjection r (ordinalSet (Order.succ κ)) (powerIn V (ordinalSet κ)) := hr
  exact ⟨powerIn_closed_extension v (D.posetIn v hp) D.code_injective gen (internallyClosed v (isRegular_succ hk) _ _)
    dV hV ((size_ordinalSet κ).trans_lt (Order.lt_succ κ)),h.size_le.trans_eq (size_ordinalSet _)⟩


private theorem ordinal_below {a : ZFSet.{u}} (ha : a ∈ ordinalSet Λ) : HereditarilyLT Λ a := by
  induction a using ZFSet.inductionOn with | h a ih =>
    exact ZFSet.hereditarily_iff.2 ⟨size_lt_of_mem ha,fun b hb => ih b hb ((ordinalSet_isOrdinal Λ).mem_trans hb ha)⟩

private theorem power_below (v : ZFCMinus V) (R : StrongLimitIn V Λ) {a : ZFSet.{u}}
    (hm : a ∈ V) (ha : HereditarilyLT Λ a) : HereditarilyLT Λ (powerIn V a) :=
  ZFSet.hereditarily_iff.2 ⟨R.power_small v hm ha.self,fun _ hx => ha.subset (mem_powerIn.1 hx).1⟩

private theorem preparation_mem (v : ZFCMinus V) (pw : HasPowerSet V) (hk : ℵ₀ ≤ κ)
    (hV : ordinalSet κ ∈ V) (dV : ordinalSet (Order.succ κ) ∈ V) : (preparation v κ hk).carrier ∈ V := by
  have hh : ({powerIn V (ordinalSet κ)} : ZFSet.{u}) ∈ V := by
    simpa only [ZFSet.pair_eq_singleton] using v.pair_mem (pw _ hV) (pw _ hV)
  exact carrier_mem v pw dV v.empty_mem hh

/-- ZFC minus Power Set in the generic extension by Coll(κ⁺,P(κ)ᵛ). -/
theorem preparation_model (v : ZFCMinus V) (pw : HasPowerSet V) (hk : ℵ₀ ≤ κ) (hV : ordinalSet κ ∈ V)
    (dV : ordinalSet (Order.succ κ) ∈ V) : let D := preparation v κ hk
    ∀ (G : Set D.Condition), GenericOver V D.code G → ZFCMinus (extension V D.code G) := by
  intro D G g; exact (D.posetIn v (preparation_mem v pw hk hV dV)).extension_zfc v D.code_injective g

/-- The preparatory collapse preserves the two weakly compact cardinals and gives |P(κ)| ≤ κ⁺. -/
theorem preparation_preservation (v : ZFCMinus V) (pw : HasPowerSet V) (R : WeaklyCompactIn V κ)
    (S : WeaklyCompactIn V Λ) (hk : ℵ₀ ≤ κ) (hlt : Order.succ κ < Λ) (hΛ : Λ.IsRegular) :
    let D := preparation v κ hk
    ∀ (G : Set D.Condition), GenericOver V D.code G →
      let W := extension V D.code G
      WeaklyCompactIn W κ ∧ WeaklyCompactIn W Λ ∧ size (powerIn W (ordinalSet κ)) ≤ Order.succ κ := by
  intro D G gen W
  have hK := mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal κ) ((size_ordinalSet κ).trans_lt ((Order.lt_succ κ).trans hlt))
  have hd := mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal (Order.succ κ)) ((size_ordinalSet _).trans_lt hlt)
  have dv := v.transitive S.mem hd
  let A := powerIn V (ordinalSet κ)
  have av : A ∈ V := pw _ R.mem
  have hh : ({A} : ZFSet.{u}) ∈ V := by simpa only [ZFSet.pair_eq_singleton] using v.pair_mem av av
  have hP := preparation_mem v pw hk R.mem dv
  let p := D.posetIn v hP
  have ha := power_below v S.strongLimit R.mem (ordinal_below hK)
  have ha' : HereditarilyLT Λ ({A} : ZFSet) := by simpa only [ZFSet.pair_eq_singleton] using ha.upair ha hΛ.1
  let B := block (Order.succ κ) {A} A
  have bv : B ∈ V := v.prod_mem (v.prod_mem hh dv) av
  have hb : HereditarilyLT Λ B := (ha'.product (ordinal_below hd) hΛ.1).product ha hΛ.1
  have hp : HereditarilyLT Λ (ZFSet.range D.code) := by
    rw [D.range_code]
    apply (power_below v S.strongLimit bv hb).subset
    intro z hz
    have hz' : z ∈ (ZFSet.powerset (block (Order.succ κ) {A} (ZFSet.sUnion {A}))).sep
        (fun t => t ∈ V ∧ Valid (Order.succ κ) ∅ {A} t) := hz
    have sub := ZFSet.mem_powerset.1 (ZFSet.mem_sep.1 hz').1
    rw [ZFSet.sUnion_singleton] at sub
    exact mem_powerIn.2 ⟨sub,(ZFSet.mem_sep.1 hz').2.1⟩
  have power := preparation_power v pw hk R.mem dv G gen
  exact ⟨R.closed_extension v p D.code_injective gen (internallyClosed v (isRegular_succ hk) _ _) dv hk (Order.lt_succ κ),
    S.extension_of_hereditaryLT v pw hΛ (hk.trans_lt ((Order.lt_succ κ).trans hlt)) p D.code_injective hp gen,
    power.1 ▸ power.2⟩


/-- Every ground set is in the extension by the preparatory collapse. -/
theorem preparation_ground (v : ZFCMinus V) (pw : HasPowerSet V) (hk : ℵ₀ ≤ κ) (hV : ordinalSet κ ∈ V)
    (dV : ordinalSet (Order.succ κ) ∈ V) : let D := preparation v κ hk
    ∀ (G : Set D.Condition), GenericOver V D.code G → V ⊆ extension V D.code G := by
  intro D G g
  have p := D.posetIn v (preparation_mem v pw hk hV dV)
  exact ground_subset_extension v (p.conditions ⊤) (g.top_mem p)

/-- Power Set in the extension by the preparatory collapse. -/
theorem preparation_powers (v : ZFCMinus V) (pw : HasPowerSet V) (hk : ℵ₀ ≤ κ) (hV : ordinalSet κ ∈ V)
    (dV : ordinalSet (Order.succ κ) ∈ V) : let D := preparation v κ hk
    ∀ (G : Set D.Condition), GenericOver V D.code G → HasPowerSet (extension V D.code G) := by
  intro D G g
  have p := D.posetIn v (preparation_mem v pw hk hV dV)
  exact extension_powerSet v pw p D.code_injective g

end
end Levy
