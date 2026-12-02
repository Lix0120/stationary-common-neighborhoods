import StationaryPH.Forcing.ModelOperations
import Mathlib.SetTheory.ZFC.Rank

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
variable {W : Set ZFSet.{u}} {K : Type u} [LinearOrder K] [WellFoundedLT K]

/-- The argument is the least ordinal in its fiber of the graph. -/
noncomputable def firstInFiber {α : Type} (x d g : α) : Fml α :=
  allIn x fun i t => (isMem t (i d)).imp (allSets fun j y =>
    (isValue y (j (i g)) (j t)).imp (isValue y (j (i g)) (j (i x))).not)

private theorem range_value_mem (h : Transitive W) {S : Set K} (f : S → ZFSet.{u})
    (hg : graph (fun a : S => ordinalValue a.1) f ∈ W) (a : S) : f a ∈ W := by
  have hp := h hg (pair_mem_graph.2 ⟨a,rfl,rfl⟩)
  have hd := h hp (ZFSet.mem_pair.2 (Or.inr rfl) :
    ({ordinalValue a.1,f a} : ZFSet) ∈ ZFSet.pair (ordinalValue a.1) (f a))
  exact h hd (ZFSet.mem_pair.2 (Or.inr rfl))

theorem hereditary_of_surjection (hs : Separation W) (ho : SeparationReplacement W)
    (S : Set K) (hS : subsetCode ordinalValue S ∈ W) (f : S → ZFSet.{u})
    (hg : graph (fun a : S => ordinalValue a.1) f ∈ W) (x : ZFSet.{u}) (hx : ∃ a, f a = x)
    (ht : ∀ a z, z ∈ f a → ∃ b, f b = z) : Hereditary W (ordinalValue (K := K)) x := by
  classical
  let v (a : S) := ordinalValue a.1
  have hv : Function.Injective v := ordinalValue_injective.comp Subtype.val_injective
  let d := subsetCode ordinalValue S
  let g := graph v f
  let T := {a : K | ∃ ha : a ∈ S, ∀ b : S, b.1 < a → f b ≠ f ⟨a,ha⟩}
  let sub (a : T) : S := ⟨a.1,a.2.choose⟩
  have hT : subsetCode ordinalValue T ∈ W := by
    let ρ : Bool → W := fun b => if b then ⟨d,hS⟩ else ⟨g,hg⟩
    let φ := firstInFiber (Sum.inl ()) (Sum.inr true) (Sum.inr false)
    have H := hs.sep_mem ho.transitive φ ρ hS (fun z => ∃ a ∈ T, ordinalValue a = z) (by
      rintro ⟨z,hz⟩ hzd
      obtain ⟨a,ha,rfl⟩ := mem_subsetCode.1 hzd
      simp only [φ,firstInFiber,realize_allIn ho.transitive,realize_allSets,
        Language.Formula.realize_imp,Language.Formula.realize_not,realize_isValue ho.transitive,
        realize_isMem,extend,Sum.elim_inl,Sum.elim_inr,ρ,Bool.false_eq_true,↓reduceIte]
      change (∀ (z : ZFSet) (_ : z ∈ ordinalValue a), z ∈ d → ∀ (y : W),
        y.1 = valueAt g z → y.1 ≠ valueAt g (v ⟨a,ha⟩)) ↔ _
      rw [show valueAt g (v ⟨a,ha⟩) = _ from valueAt_graph hv ⟨a,ha⟩]
      constructor
      · intro H
        refine ⟨a,⟨ha,fun b hba he => ?_⟩,rfl⟩
        exact H (v b) (ordinalValue_mem_of_lt hba) (mem_subsetCode.2 ⟨b.1,b.2,rfl⟩)
          ⟨f b,range_value_mem ho.transitive f hg b⟩ (valueAt_graph hv b).symm he
      · rintro ⟨b,⟨hb,H⟩,he⟩
        obtain rfl := ordinalValue_injective he
        intro z hz hzd y hy
        obtain ⟨c,hc,rfl⟩ := mem_subsetCode.1 hzd
        have ev := valueAt_graph (f := f) hv (⟨c,hc⟩ : S)
        exact fun he => H ⟨c,hc⟩ (ordinalValue_mem.1 hz) ((hy.trans ev).symm.trans he))
    have he : d.sep (fun z => ∃ a ∈ T, ordinalValue a = z) = subsetCode ordinalValue T := by
      apply ZFSet.ext; intro z; rw [ZFSet.mem_sep]
      conv_rhs => rw [mem_subsetCode]
      exact ⟨And.right,fun h => ⟨by obtain ⟨a,ha,rfl⟩ := h; exact mem_subsetCode.2 ⟨a,ha.choose,rfl⟩,h⟩⟩
    exact he ▸ H
  have hsur (b : S) : ∃ a : T, f (sub a) = f b := by
    let U := {a : K | ∃ ha : a ∈ S, f ⟨a,ha⟩ = f b}
    have hu : U.Nonempty := ⟨b.val,b.2,rfl⟩
    let a := wellFounded_lt.min U hu
    obtain ⟨ha,he⟩ := wellFounded_lt.min_mem U hu
    have hm : a ∈ T := ⟨ha,fun c hc h => wellFounded_lt.not_lt_min U hu ⟨c.prop,h.trans he⟩ hc⟩
    exact ⟨⟨a,hm⟩,he⟩
  refine ⟨T,hT,f ∘ sub,?_,?_,?_,?_⟩
  · intro a b hab
    apply Subtype.ext
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · exact False.elim (b.2.choose_spec (sub a) h hab)
    · exact h
    · exact False.elim (a.2.choose_spec (sub b) h hab.symm)
  · have H := ho.image_mem (v := fun a : T => ordinalValue a.1) hT (Term.pair .input (Term.app (.param hg) .input))
    change ZFSet.range (fun a : T => ZFSet.pair (ordinalValue a.1) (f (sub a))) ∈ W
    change ZFSet.range (fun a : T => ZFSet.pair (ordinalValue a.1) (valueAt g (ordinalValue a.1))) ∈ W at H
    simpa only [show ∀ a : T, valueAt g (ordinalValue a.1) = f (sub a) from fun a => valueAt_graph hv (sub a)] using H
  · obtain ⟨b,rfl⟩ := hx
    exact hsur b
  · intro a z hz
    obtain ⟨b,rfl⟩ := ht (sub a) z hz
    exact hsur b

/-- An internal subset of a hereditarily small set is hereditarily small.
Restrict the predecessors of the index for the set, then collapse the relation again. -/
theorem hereditary_of_subset (modM : ZFCMinus W) {x y : ZFSet.{u}} (hx : Hereditary W (ordinalValue (K := K)) x)
    (hy : y ∈ W) (hyx : y ⊆ x) : Hereditary W (ordinalValue (K := K)) y := by
  obtain ⟨S,hS,f,hf,hg,⟨a,ha⟩,htrans⟩ := hx
  let v (b : S) := ordinalValue b.1
  have hv : Function.Injective v := ordinalValue_injective.comp Subtype.val_injective
  let t := ZFSet.range f
  have ops := modM.separationReplacement
  have ht : t ∈ W := by simpa only [graphRange_graph] using ops.range_mem hg
  have hxW : x ∈ W := modM.transitive ht (ZFSet.mem_range.2 ⟨a,ha⟩)
  let r (b c : S) := f b ∈ f c ∧ (f c = x → f b ∈ y)
  have wf : WellFounded r := Subrelation.wf (fun {_ _} h => h.1) (InvImage.wf f ZFSet.mem_wf)
  let R := (ZFSet.prod t t).sep (fun z => ∃ b ∈ t, ∃ c ∈ t, z = ZFSet.pair b c ∧ b ∈ c ∧ (c = x → b ∈ y))
  let φ : Fml (Unit ⊕ Fin 3) := exIn (Sum.inr 0) fun i b => exIn (i (Sum.inr 0)) fun j c =>
    isPair (j (i (Sum.inl ()))) (j b) c ⊓ isMem (j b) c ⊓
      (isEq c (j (i (Sum.inr 1)))).imp (isMem (j b) (j (i (Sum.inr 2))))
  have hR : R ∈ W := modM.toSeparation.sep_mem modM.transitive φ
    ![⟨t,ht⟩,⟨x,hxW⟩,⟨y,hy⟩] (ops.prod_mem ht ht) _ (by
      intro z _
      simp only [φ,realize_exIn modM.transitive,Language.Formula.realize_inf,realize_isPair modM.transitive,
        realize_isMem,realize_isEq,Language.Formula.realize_imp,extend,Sum.elim_inl,Sum.elim_inr,
        exists_prop,and_assoc]
      rfl)
  have hr (b c : S) : ZFSet.pair (f b) (f c) ∈ R ↔ r b c := by
    rw [show R = _ from rfl,ZFSet.mem_sep]
    have hb : f b ∈ t := ZFSet.mem_range.2 ⟨b,rfl⟩
    have hc : f c ∈ t := ZFSet.mem_range.2 ⟨c,rfl⟩
    constructor
    · rintro ⟨_,b',_,c',_,he,hm,hh⟩
      obtain ⟨he₁,he₂⟩ := ZFSet.pair_inj.1 he
      exact ⟨he₁ ▸ he₂ ▸ hm,he₁ ▸ he₂ ▸ hh⟩
    · intro h
      exact ⟨ZFSet.pair_mem_prod.2 ⟨hb,hc⟩,f b,hb,f c,hc,rfl,h⟩
  let C := collapse r wf
  have hgC := modM.collapse_graph_mem f ht wf ⟨R,hR⟩ hr
  have he (b : S) : (f b).rank < x.rank → C b = f b := by
    induction b using wf.induction with
    | h b ih =>
      intro hlt
      have hne : f b ≠ x := by
        intro h; rw [h] at hlt; exact lt_irrefl _ hlt
      apply ZFSet.ext; intro z; rw [show C b = _ from rfl,mem_collapse]
      constructor
      · rintro ⟨c,hcb,rfl⟩
        change C c ∈ f b
        rw [ih c hcb ((ZFSet.rank_lt_of_mem hcb.1).trans hlt)]; exact hcb.1
      · intro hz
        obtain ⟨c,rfl⟩ := htrans b z hz
        have hcb : r c b := ⟨hz,fun h => (hne h).elim⟩
        exact ⟨c,hcb,ih c hcb ((ZFSet.rank_lt_of_mem hz).trans hlt)⟩
  have hg' : graph v C ∈ W := by
    have hh := ops.image_mem (v := v) hS (Term.pair .input (Term.app (.param hgC) (Term.app (.param hg) .input)))
    simpa only [v,valueAt_graph ordinalValue_injective, valueAt_graph hv, valueAt_graph hf] using hh
  apply hereditary_of_surjection modM.toSeparation ops S hS C hg'
  · refine ⟨a,?_⟩
    apply ZFSet.ext; intro z; rw [show C a = _ from rfl,mem_collapse]
    constructor
    · rintro ⟨b,hba,rfl⟩
      have hm := hba.2 ha
      change C b ∈ y
      rw [he b (ZFSet.rank_lt_of_mem (hyx hm))]; exact hm
    · intro hz
      obtain ⟨b,rfl⟩ := htrans a z (ha ▸ hyx hz)
      exact ⟨b,⟨ha ▸ hyx hz,fun _ => hz⟩,he b (ZFSet.rank_lt_of_mem (hyx hz))⟩
  · intro b z hz
    obtain ⟨c,_,he⟩ := (mem_collapse wf b z).1 hz
    exact ⟨c,he⟩

end Forcing.SetFormula
