import StationaryPH.Levy.BoundedPower
import StationaryPH.Levy.RamseyExtension
import StationaryPH.Levy.NoNewSubsets

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {ν κ : Cardinal.{u}}

/-- The graph of a function from θ to κ, for θ < κ, codes a small subset of κ.
The enumeration of bounded subsets in V therefore bounds κ to every power below κ. -/
theorem powerlt_eq_of_boundedPower (v : ZFCMinus V) (hk : κ.IsRegular) (kV : ordinalSet κ ∈ V)
    (nn : NoNewSequences V κ) (hb : boundedPower V κ ∈ hereditarySets V κ.ord.toType) : κ ^< κ = κ := by
  let E := Enumeration.elements v hb
  let pair := (OrdinalPairing.pairing hk.1).toEquiv
  apply le_antisymm (powerlt_le.2 ?_) (by simpa only [power_one] using le_powerlt κ (one_lt_aleph0.trans_le hk.1))
  intro θ hθ
  let e := Ordinal.principalSegToType (ord_lt_ord.2 hθ)
  let code (f : θ.ord.toType → κ.ord.toType) := ZFSet.range fun i => vertex κ (pair (e i,f i))
  have mem (f : θ.ord.toType → κ.ord.toType) : code f ∈ boundedPower V κ := by
    have hs : size (code f) < κ := (card_range_le _).trans_lt ((mk_ord_toType θ).trans_lt hθ)
    have sub : code f ⊆ ordinalSet κ := by
      intro x hx; obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hx; exact ZFSet.mem_range.2 ⟨_,rfl⟩
    rw [boundedPower_eq_smallPower hk,mem_smallPower]
    exact ⟨⟨sub,small_subset_of_noNewSequences v nn kV sub hs⟩,hs⟩
  let idx (f : θ.ord.toType → κ.ord.toType) := E.index (equivShrink _ ⟨code f,mem f⟩)
  have inj : Function.Injective idx := by
    intro f g h
    have eq : code f = code g := congrArg Subtype.val ((equivShrink _).injective (E.index.injective h))
    funext i
    have hi : vertex κ (pair (e i,f i)) ∈ code g := eq ▸ ZFSet.mem_range.2 ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := ZFSet.mem_range.1 hi
    have he : (e j,g j) = (e i,f i) := pair.injective (ordinalValue_injective hj)
    obtain rfl : j = i := e.injective (congrArg Prod.fst he)
    exact (congrArg Prod.snd he).symm
  simpa only [mk_arrow,lift_id,mk_ord_toType] using mk_le_of_injective inj

/-- Cardinal arithmetic after the Lévy collapse and a <κ-distributive second forcing. -/
theorem powerlt_two_extensions {Q : Type u} [Preorder Q] [OrderTop Q] {c : Q → ZFSet.{u}}
    (v : ZFCMinus V) (pw : HasPowerSet V) (s : StrongLimitIn V κ)
    (hn : ν.IsRegular) (hlt : ν < κ) (kV : ordinalSet κ ∈ V) :
    let D := collapse v ν (aleph0_pos.trans_le hn.1) (ordinalSet ν) (ordinalSet κ)
    ∀ (G : Set D.Condition), GenericOver V D.code G →
      let W := extension V D.code G
      ∀ (_ : PosetIn W c), Function.Injective c → ∀ (H : Set Q), GenericOver W c H →
        Descent.Distributive κ Q → extension W c H = Set.univ → κ = Order.succ ν ∧ κ ^< κ = κ := by
  intro D G gen W q hc H genH dis ambient
  have nV := v.transitive kV (mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal ν) ((size_ordinalSet ν).trans_lt hlt))
  have hP : D.carrier ∈ V := carrier_mem v pw nV nV kV
  let p := D.posetIn v hP
  have wm := p.extension_zfc v D.code_injective gen
  have kW := ground_subset_extension v (p.conditions ⊤) (SetFormula.GenericOver.top_mem gen p) kV
  have sem := successor_in_extension v hn.1 hlt kV hP G gen
  have succ := eq_succ_of_collapsed wm.transitive hlt sem.2.1.1 sem.2.2.2
  have hk : κ.IsRegular := succ ▸ isRegular_succ hn.1
  have nn : NoNewSequences W κ := fun δ hd f a ha hf =>
    q.sequence_mem_of_distributive wm hc genH dis kW δ hd f a ha hf (ambient.symm ▸ trivial)
  have seq := ordinalSequences_of_extension v pw hn hlt kV G gen (fun δ hd f =>
    nn δ (hd.trans (ord_lt_ord.2 hlt)) (vertex κ ∘ f) (ordinalSet κ) kW (fun i => ZFSet.mem_range.2 ⟨f i,rfl⟩))
  exact ⟨succ,powerlt_eq_of_boundedPower wm hk kW nn (boundedPower_hereditary v pw s hk hn hlt kV seq G gen)⟩

end
end Levy
