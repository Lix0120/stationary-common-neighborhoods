import StationaryPH.Levy.SmallPower
import StationaryPH.Levy.SmallPreservationPower

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {ν κ : Cardinal.{u}} {V : Set ZFSet.{u}} {I : Type u}

/-- The decisions for fewer than κ membership statements occur on a common bounded stage. -/
private theorem bounded_decisions (hk : κ.IsRegular) (hn : ν.IsRegular) (hlt : ν < κ)
    (cc : ∀ A : Set (groundPoset ν κ hn.1).Condition, IsAntichain Compatible A → #A < κ)
    (hs : #I < κ) (D : I → (groundPoset ν κ hn.1).Condition → Prop)
    (mono : ∀ i p q, q ≤ p → D i p → D i q) :
    ∃ b : κ.ord.toType, ∀ i p, D i p → ∀ q ≤ p, ∃ r ≤ q, ∃ a, r ≤ a ∧ D i a ∧ Below b a := by
  let dec i := {p : (groundPoset ν κ hn.1).Condition | D i p ∨ ∀ q ≤ p, ¬D i q}
  have dense i (p : (groundPoset ν κ hn.1).Condition) : ∃ q ≤ p, q ∈ dec i := by
    by_cases h : ∃ q ≤ p, D i q
    · obtain ⟨q,hq,hd⟩ := h; exact ⟨q,hq,Or.inl hd⟩
    · exact ⟨p,le_rfl,Or.inr (fun q hq hd => h ⟨q,hq,hd⟩)⟩
  choose A hdec hA pred using fun i => exists_predense_antichain (dec i) (dense i)
  choose bound hb using fun p : (groundPoset ν κ hn.1).Condition => below_some hk hlt p
  choose b hi using fun i => upperBound hk (cc (A i) (hA i)) (fun a : A i => bound a.1)
  obtain ⟨c,hc⟩ := upperBound hk hs b
  refine ⟨c,?_⟩
  intro i p hp q hq
  obtain ⟨a,ha,r,hr,hra⟩ := pred i q
  exact ⟨r,hr,a,hra,(hdec i ha).resolve_right (fun h => h r hra (mono i p r (hr.trans hq) hp)),
    below_mono ((hi i ⟨a,ha⟩).trans (hc i)) (hb a)⟩

/-- A bounded subset of κ in V[G] has a ground nice name with fewer than κ tags. -/
theorem bounded_nice_name (v : ZFCMinus V) (pw : HasPowerSet V) (H : StrongLimitIn V κ)
    (hk : κ.IsRegular) (hn : ν.IsRegular) (hlt : ν < κ) (kV : ordinalSet κ ∈ V)
    (seq : HasOrdinalSequences V ν κ) :
    let D := groundPoset ν κ hn.1
    ∀ (G : Set D.Condition), GenericOver V D.code G → ∀ d ∈ ordinalSet κ, ∀ x,
      x ∈ extension V D.code G → x ⊆ d → ∃ σ : Name D.Condition,
        σ.code D.code ∈ smallPower V κ (checkRectangle (vertex κ) D.code) ∧ σ.val G = x := by
  intro D G gen d hd x hx hxd
  obtain ⟨τ,hτ,rfl⟩ := hx
  have hP := (ground_mem_iff_sequences v pw hk kV hlt).2 seq
  let pV := D.posetIn v hP
  have ht := SetFormula.GenericOver.top_mem gen pV
  let f := groundElement d
  have hf : Function.Injective f := Subtype.val_injective.comp (equivShrink _).symm.injective
  have dV := v.transitive kV hd
  have hd' : ZFSet.range f ∈ V := (range_groundElement d).symm ▸ dV
  let c (i) := (check (f i)).code D.code
  let rel (i) (p : D.Condition) := (check (f i)).ForcesMem τ p
  obtain ⟨b,hb⟩ := bounded_decisions hk hn hlt (chainCondition_in v pw H hk hn hlt kV seq)
    (size_lt_of_mem hd) rel (fun _ _ _ h => Name.forcesMem_mono h)
  let B := stage D.carrier ν (vertex κ b)
  have hν := v.transitive kV (mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal ν) ((size_ordinalSet ν).trans_lt hlt))
  have hbk : vertex κ b ∈ ordinalSet κ := ZFSet.mem_range.2 ⟨b,rfl⟩
  have hB : B ∈ V := by
    let ρ : Bool → V := Bool.rec ⟨_,hν⟩ ⟨_,v.transitive kV hbk⟩
    exact v.sep_mem v.transitive (validF (.inr false) (.inr false) (.inr true) (.inl ())) ρ hP _
      (fun _ _ => realize_validF v _ _ _ _ _ rfl)
  let thin : SubsetName D.Condition (Shrink.{u} d.toSet) := {s | rel s.1 s.2 ∧ D.code s.2 ∈ B}
  let rect := ZFSet.prod (ZFSet.range c) B
  let σ := thin.toName f
  have sub : σ.code D.code ⊆ rect := by
    intro z hz
    obtain ⟨⟨⟨i,q⟩,_,hb'⟩,rfl⟩ := ZFSet.mem_range.1 hz
    exact ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_range.2 ⟨i,rfl⟩,hb'⟩
  have eq : σ.code D.code = ((niceRestriction τ f).toName f).code D.code ∩ rect := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_inter]
    constructor
    · intro hz
      obtain ⟨⟨⟨i,q⟩,h,hs⟩,rfl⟩ := ZFSet.mem_range.1 hz
      exact ⟨ZFSet.mem_range.2 ⟨⟨(i,q),h⟩,rfl⟩,sub hz⟩
    · rintro ⟨hz,hs⟩
      obtain ⟨⟨⟨i,q⟩,h⟩,rfl⟩ := ZFSet.mem_range.1 hz
      exact ZFSet.mem_range.2 ⟨⟨(i,q),h,(ZFSet.pair_mem_prod.1 hs).2⟩,rfl⟩
  have hm : σ.code D.code ∈ V := eq.symm ▸ inter_mem_model v.separationReplacement
    (pV.niceRestriction_mem v f hd' τ hτ _ (pV.definesForcing D.code_injective v _))
    (v.prod_mem (v.checkImage_mem (pV.conditions ⊤) f hd') hB)
  have rs : size rect < κ := (size_product_le _ _).trans_lt (mul_lt_of_lt hk.1
    ((card_range_le c).trans_lt (size_lt_of_mem hd)) (stage_small_in v H hk.1 hlt kV hP hbk))
  have sub' : rect ⊆ checkRectangle (vertex κ) D.code := by
    intro t ht'
    obtain ⟨y,hy,s,hs,rfl⟩ := ZFSet.mem_prod.1 ht'
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hy
    obtain ⟨j,hj⟩ := ZFSet.mem_range.1 ((ordinalSet_isOrdinal κ).mem_trans ((equivShrink d.toSet).symm i).2 hd)
    exact ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_range.2 ⟨j,congrArg (fun z => (check z).code D.code) hj⟩,
      D.range_code.symm ▸ (ZFSet.mem_sep.1 hs).1⟩
  refine ⟨σ,mem_smallPower.2 ⟨⟨fun _ hz => sub' (sub hz),hm⟩,(size_mono sub).trans_lt rs⟩,?_⟩
  have truth (a : Name D.Condition) (ha : a.code D.code ∈ V) (i) :
      f i ∈ a.val G ↔ ∃ q ∈ G, (check (f i)).ForcesMem a q := by
    simpa only [val_check ht] using gen.atomic_mem_iff v.separationReplacement.toSetOperations
      (pV.atomicDefinability v D.code_injective) (v.checkCode_mem _ (pV.conditions ⊤)
        (v.transitive hd' (ZFSet.mem_range.2 ⟨i,rfl⟩))) ha
  apply ZFSet.ext; intro z
  constructor
  · intro hz
    obtain ⟨⟨⟨i,q⟩,h,_⟩,hq,he⟩ := σ.mem_val_iff_tag G z |>.1 hz
    change (check (f i)).val G = z at he
    rw [val_check ht] at he
    exact he ▸ (truth τ hτ i).2 ⟨q,hq,h⟩
  · intro hz
    obtain ⟨i,hi⟩ := ZFSet.mem_range.1 (show z ∈ ZFSet.range f from (range_groundElement d).symm ▸ hxd hz)
    obtain ⟨p,hp,h⟩ := (truth τ hτ i).1 (hi.symm ▸ hz)
    apply hi ▸ (truth σ hm i).2 ⟨p,hp,(thin.forces_iff_mem hf i p).1 ?_⟩
    intro q hq
    obtain ⟨r,hr,a,hra,ha,ab⟩ := hb i p h q hq
    exact ⟨r,hr,a,hra,ha,ZFSet.mem_sep.2 ⟨D.code_mem a,(below_iff b a).1 ab⟩⟩

end
end Levy
