import StationaryPH.Levy.CardinalArithmetic

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {κ : Cardinal.{u}} {V : Set ZFSet.{u}}

def smallPower (V : Set ZFSet.{u}) (κ : Cardinal.{u}) (A : ZFSet.{u}) :=
  (powerIn V A).sep (fun s => size s < κ)

@[simp] theorem mem_smallPower {A s : ZFSet.{u}} :
    s ∈ smallPower V κ A ↔ (s ⊆ A ∧ s ∈ V) ∧ size s < κ := by
  simp only [smallPower,ZFSet.mem_sep,mem_powerIn]

private def prefixSet (g A d : ZFSet.{u}) := A.sep (fun y => ∃ z ∈ d, ZFSet.pair z y ∈ g)

private def prefixF {α : Type} (y d g : α) : Fml α :=
  exIn d fun j x => exIn (j g) fun k p => isPair p (k x) (k (j y))

private theorem realize_prefixF (v : ZFCMinus V) {α : Type} (ρ : α → V) (y d g : α) :
    (prefixF y d g).Realize ρ ↔ ∃ x ∈ (ρ d).1, ZFSet.pair x (ρ y).1 ∈ (ρ g).1 := by
  simp only [prefixF,realize_exIn v.transitive,realize_isPair v.transitive,exists_prop,extend,Sum.elim_inl,Sum.elim_inr]
  exact exists_congr (fun x => and_congr_right (fun _ => ⟨fun ⟨p,hp,he⟩ => he ▸ hp,
    fun hp => ⟨_,hp,rfl⟩⟩))

private theorem prefixSet_mem (v : ZFCMinus V) {A g d : ZFSet.{u}} (ha : A ∈ V) (hg : g ∈ V) (hd : d ∈ V) :
    prefixSet g A d ∈ V :=
  v.sep_mem v.transitive (prefixF (.inl ()) (.inr false) (.inr true))
    (Bool.rec ⟨_,hd⟩ ⟨_,hg⟩) ha _ (fun _ _ => realize_prefixF v _ _ _ _)

private def powerPrefixF {α : Type} (n A g d : α) : Fml α :=
  allSets fun j s => (isMem s (j n)).iff
    (allIn s fun k y => isMem y (k (j A)) ⊓ prefixF y (k (j d)) (k (j g)))

private theorem realize_powerPrefixF (v : ZFCMinus V) {α : Type} (ρ : α → V) (n A g d : α) :
    (powerPrefixF n A g d).Realize ρ ↔ (ρ n).1 = powerIn V (prefixSet (ρ g).1 (ρ A).1 (ρ d).1) := by
  simp only [powerPrefixF,realize_allSets,Language.Formula.realize_iff,realize_isMem,realize_allIn v.transitive,
    Language.Formula.realize_inf,realize_prefixF v,extend,Sum.elim_inl,Sum.elim_inr]
  have h (s : V) : s.1 ∈ powerIn V (prefixSet (ρ g).1 (ρ A).1 (ρ d).1) ↔
      ∀ y ∈ s.1, y ∈ (ρ A).1 ∧ ∃ i ∈ (ρ d).1, ZFSet.pair i y ∈ (ρ g).1 := by
    rw [mem_powerIn,and_iff_left s.2]
    exact forall_congr' (fun y => forall_congr' (fun _ => ZFSet.mem_sep))
  exact ⟨fun H => ext_on (fun _ => v.transitive (ρ n).2) (fun _ hs => (mem_powerIn.1 hs).2)
    (fun s => (H s).trans (h s).symm),fun H s => H ▸ h s⟩

/-- In the strong limit ground model, the set of subsets of A of size less than κ
is in H(κ⁺) whenever A is in H(κ⁺). -/
theorem smallPower_hereditary (v : ZFCMinus V) (pw : HasPowerSet V) (H : StrongLimitIn V κ)
    (hk : κ.IsRegular) (kV : ordinalSet κ ∈ V) {A : ZFSet.{u}} (hA : A ∈ hereditarySets V κ.ord.toType) :
    smallPower V κ A ∈ hereditarySets V κ.ord.toType := by
  let E := Enumeration.elements v hA
  let g := graph (vertex κ ∘ E.index) (groundElement A)
  have hg : g ∈ V := E.graph_mem
  have aV := hereditarySets_subset v hA
  have inj : Function.Injective (vertex κ ∘ E.index) := ordinalValue_injective.comp E.index.injective
  let B d := prefixSet g A d
  let N d := powerIn V (B d)
  have bv {d : ZFSet.{u}} (hd : d ∈ ordinalSet κ) : B d ∈ V := prefixSet_mem v aV hg (v.transitive kV hd)
  have bound (d : ZFSet.{u}) : size (B d) ≤ size d := by
    let vals (i : Shrink.{u} d.toSet) := valueAt g (groundElement d i)
    apply (size_mono (b := ZFSet.range vals) ?_).trans (card_range_le vals)
    intro y hy
    obtain ⟨t,ht,hty⟩ := (ZFSet.mem_sep.1 hy).2
    obtain ⟨j,rfl,rfl⟩ := pair_mem_graph.1 hty
    let i := equivShrink d.toSet ⟨(vertex κ ∘ E.index) j,ht⟩
    exact ZFSet.mem_range.2 ⟨i,by simpa only [vals,i,groundElement,Equiv.symm_apply_apply] using
      (valueAt_graph (f := groundElement A) inj j)⟩
  have nh {d : ZFSet.{u}} (hd : d ∈ ordinalSet κ) : N d ∈ hereditarySets V κ.ord.toType := by
    apply hereditary_of_small v hk.1 kV (pw _ (bv hd)) (H.power_small v (bv hd) ((bound d).trans_lt (size_lt_of_mem hd)))
    intro s hs
    exact hereditary_of_subset v hA (mem_powerIn.1 hs).2 (fun _ hy => (ZFSet.mem_sep.1 ((mem_powerIn.1 hs).1 hy)).1)
  let φ : Fml (Unit ⊕ (Unit ⊕ Bool)) := powerPrefixF (.inr (.inl ())) (.inr (.inr false)) (.inr (.inr true)) (.inl ())
  let ρ : Bool → V := Bool.rec ⟨_,aV⟩ ⟨_,hg⟩
  have hφ (x y : V) : φ.Realize (relationEnv x y ρ) ↔ y.1 = N x.1 := realize_powerPrefixF v _ _ _ _ _
  obtain ⟨f,hf,hvals⟩ := v.uniformize φ ρ ⟨_,kV⟩ (fun x hx => ⟨⟨_,pw _ (bv hx)⟩,(hφ _ _).2 rfl⟩)
  let t := graph Subtype.val (fun i => (f i).1)
  let i' (i : κ.ord.toType) : (ordinalSet κ).toSet := ⟨vertex κ i,ZFSet.mem_range.2 ⟨i,rfl⟩⟩
  have hv (i : κ.ord.toType) : valueAt t (vertex κ i) = N (vertex κ i) :=
    (valueAt_graph (f := fun i => (f i).1) Subtype.val_injective (i' i)).trans ((hφ _ _).1 (hvals (i' i)))
  have trm : Term V (vertex κ) (fun i => N (vertex κ i)) := by
    have T : Term V (vertex κ) (fun i => valueAt t (vertex κ i)) := .app (.param hf) .input
    simpa only [hv] using T
  have hr := ((Enumeration.identity v kV).map v trm).hereditary_range v hk.1 kV
    (fun i => nh (ZFSet.mem_range.2 ⟨i,rfl⟩))
  have eq : smallPower V κ A = ZFSet.sUnion (ZFSet.range (fun i : κ.ord.toType => N (vertex κ i))) := by
    apply ZFSet.ext; intro s; rw [mem_smallPower,ZFSet.mem_sUnion]
    constructor
    · rintro ⟨⟨hsub,hs⟩,small⟩
      let j (i : Shrink.{u} s.toSet) := equivShrink A.toSet ⟨groundElement s i,hsub ((equivShrink _).symm i).2⟩
      obtain ⟨b,hb⟩ := upperBound hk small (fun i => E.index (j i))
      refine ⟨N (vertex κ b),ZFSet.mem_range.2 ⟨b,rfl⟩,mem_powerIn.2 ⟨?_,hs⟩⟩
      intro y hy
      let i := equivShrink s.toSet ⟨y,hy⟩
      exact ZFSet.mem_sep.2 ⟨hsub hy,_,ordinalValue_mem_of_lt (hb i),pair_mem_graph.2 ⟨j i,rfl,by simp [j,i,groundElement]⟩⟩
    · rintro ⟨t,ht,hs⟩
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 ht
      obtain ⟨sub,hm⟩ := mem_powerIn.1 hs
      exact ⟨⟨fun _ hy => (ZFSet.mem_sep.1 (sub hy)).1,hm⟩,(size_mono sub).trans_lt ((bound _).trans_lt
        (size_lt_of_mem (ZFSet.mem_range.2 ⟨i,rfl⟩)))⟩
  exact eq.symm ▸ hereditary_union v hk.1 kV hr

end
end Levy
