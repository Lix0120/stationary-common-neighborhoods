import StationaryPH.Forcing.NamedModel
import StationaryPH.Iteration.FixedConditions

namespace Forcing.ForcedEmbedding
open Set Cardinal FirstOrder Extraction Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {κ : Cardinal.{u}} {W : Set ZFSet.{u}} {Q : Type u} [Preorder Q] [OrderTop Q] {p : Q}
variable (j : ForcedEmbedding W κ Q p)

theorem image_mem {x y : W} (h : x.1 ∈ y.1) : (j.image x).1.ForcesMem (j.image y).1 p := by
  let ρ : Fin 2 → W := ![x,y]
  exact j.elementary (isMem (0 : Fin 2) 1) ρ ((realize_isMem ρ 0 1).2 h)

theorem fixed_of_mem_ordinal {x : W} (h : x.1 ∈ Levy.ordinalSet κ) :
    (j.image x).1.ForcesEq (check x.1) p := by
  obtain ⟨i,hi⟩ := ZFSet.mem_range.1 h
  obtain ⟨x,hx⟩ := x
  change ordinalValue i = x at hi
  subst x
  exact j.fixed i hx

private def evalF := isValue (0 : Fin 3) 1 2

private def coveredF : Fml (Fin 3) :=
  allIn 0 fun l y => exIn (l 1) fun k i => evalF.relabel ![k y,k (l 2),i]

private def uniqueF : Fml (Fin 3) :=
  allSets fun l y => (evalF.relabel ![y,l 1,l 2]).imp (isEq y (l 0))

/-- An elementary embedding forced below p fixes a small set of fixed points. -/
theorem fixed_small (a : W) (hs : Levy.size a.1 < κ)
    (hf : ∀ x : W, x.1 ∈ a.1 → (j.image x).1.ForcesEq (check x.1) p) :
    (j.image a).1.ForcesEq (check a.1) p := by
  obtain ⟨o,ho,e,hg⟩ := j.source.wellOrder a
  let g : W := ⟨graph (fun i : o.1.toSet => i.1) (fun i => (e i).1),hg⟩
  have hoc : Levy.size o.1 = Levy.size a.1 := mk_congr (((equivShrink _).symm.trans e).trans (equivShrink _))
  have hok := Levy.mem_of_ordinal_of_size_lt ho (hoc ▸ hs)
  let ρ : Fin 3 → W := ![a,o,g]
  have hc : coveredF.Realize ρ := by
    simp only [coveredF,realize_allIn j.source.transitive,realize_exIn j.source.transitive,
      Language.Formula.realize_relabel,evalF,realize_isValue j.source.transitive,extend,Sum.elim_inl,Sum.elim_inr]
    intro y hy
    let i := e.symm ⟨y,hy⟩
    refine ⟨i.1,i.2,?_⟩
    exact (congrArg Subtype.val (e.apply_symm_apply (⟨y,hy⟩ : a.1.toSet))).symm.trans
      (valueAt_graph (f := fun i => (e i).1) Subtype.val_injective i).symm
  have H := j.elementary coveredF ρ hc
  unfold coveredF allIn at H
  apply Name.forcesEq_of_mem_iff
  intro z q hq
  constructor
  · intro hz
    obtain ⟨y,hy⟩ := extend_local_name j.target p q j.seed z (j.transitive _ _ q hq
      (Name.forcesMem_mono hq (j.image a).2) hz)
    have hy' := Name.forcesMem_congr (Name.forcesEq_symm hy) (Name.forcesEq_refl _ _) hz
    have Hq := ((holds_allSets _ _ _).1 H y) q hq hy'
    apply Name.forcesMem_of_dense
    intro q' hq'
    let args := addArg (j.image ∘ ρ) y
    obtain ⟨r,hr,t,ht,Hr⟩ := (holds_exIn _ _ args q).1 Hq q' hq'
    have ht' := Name.forcesMem_congr (Name.forcesEq_refl _ _)
      (Name.forcesEq_mono (hr.trans (hq'.trans hq)) (j.fixed_of_mem_ordinal hok)) ht
    obtain ⟨s,hs,k,hk,he⟩ := Name.dense_check_eq ht' r le_rfl
    let i : o.1.toSet := ⟨k,hk⟩
    let b : W := ⟨k,j.source.transitive o.2 hk⟩
    let v : W := ⟨(e i).1,j.source.transitive a.2 (e i).2⟩
    let η : Fin 3 → W := ![v,g,b]
    have hu : uniqueF.Realize η := by
      simp only [uniqueF,realize_allSets,Language.Formula.realize_imp,Language.Formula.realize_relabel,evalF,
        realize_isValue j.source.transitive,realize_isEq,extend,Sum.elim_inl,Sum.elim_inr]
      intro w hw
      exact hw.trans (valueAt_graph (f := fun i => (e i).1) Subtype.val_injective i)
    have Hu₀ := j.elementary uniqueF η hu
    unfold uniqueF at Hu₀
    have Hu := (holds_allSets _ _ _).1 Hu₀ y
    have hsp := hs.trans (hr.trans (hq'.trans hq))
    let f : Fin 3 → (Fin 3 ⊕ Unit) ⊕ Unit := ![.inl (.inr ()),.inl (.inl 2),.inr ()]
    let f' : Fin 3 → Fin 3 ⊕ Unit := ![.inr (),.inl 1,.inl 2]
    let args' := addArg (j.image ∘ η) y
    have hsval := (holds_relabel (T := j.T) evalF f (addArg args t) r).1 Hr
    have hf' (n : Fin 3) : ((addArg args t ∘ f) n).1.ForcesEq ((args' ∘ f') n).1 s := by
      fin_cases n
      · exact Name.forcesEq_refl _ _
      · exact Name.forcesEq_refl _ _
      · exact Name.forcesEq_trans he (Name.forcesEq_symm (Name.forcesEq_mono hsp
          (j.fixed_of_mem_ordinal (x := b) ((Levy.ordinalSet_isOrdinal κ).mem_trans hk hok))))
    have hval := (forces_congr evalF _ _ Fin.elim0 Fin.elim0 _ hf' (fun n => n.elim0)).1
      (forces_mono _ _ _ _ hs hsval)
    have ey : y.1.ForcesEq (j.image v).1 s := Hu s hsp ((holds_relabel evalF f' args' s).2 hval)
    have ez := Name.forcesEq_trans (Name.forcesEq_symm (Name.forcesEq_mono (hs.trans (hr.trans hq')) hy))
      (Name.forcesEq_trans ey (Name.forcesEq_mono hsp (hf v (e i).2)))
    exact ⟨s,hs.trans hr,Name.forcesMem_congr (Name.forcesEq_symm ez) (Name.forcesEq_refl _ _)
      ((Name.forcesMem_check_iff v.1 a.1 s).2 (e i).2)⟩
  · intro hz
    apply Name.forcesMem_of_dense
    intro r hr
    obtain ⟨s,hs,b,hb,he⟩ := Name.dense_check_eq hz r hr
    let v : W := ⟨b,j.source.transitive a.2 hb⟩
    have hsp := hs.trans (hr.trans hq)
    have eqv := Name.forcesEq_trans he (Name.forcesEq_symm (Name.forcesEq_mono hsp (hf v hb)))
    exact ⟨s,hs,Name.forcesMem_congr (Name.forcesEq_symm eqv) (Name.forcesEq_refl _ _)
      (Name.forcesMem_mono hsp (j.image_mem (x := v) (y := a) hb))⟩

theorem fixed_doubleton (hu : ℵ₀ < κ) (x y : W)
    (hx : (j.image x).1.ForcesEq (check x.1) p) (hy : (j.image y).1.ForcesEq (check y.1) p) :
    (j.image ⟨({x.1,y.1} : ZFSet),j.source.pair_mem x.2 y.2⟩).1.ForcesEq
      (check {x.1,y.1}) p := by
  let f (b : ULift.{u} Bool) := if b.down then x.1 else y.1
  have hsub : ({x.1,y.1} : ZFSet) ⊆ ZFSet.range f := by
    intro z hz
    rcases ZFSet.mem_insert_iff.1 hz with rfl|hz
    · exact ZFSet.mem_range.2 ⟨⟨true⟩,rfl⟩
    · obtain rfl := ZFSet.mem_singleton.1 hz
      exact ZFSet.mem_range.2 ⟨⟨false⟩,rfl⟩
  apply j.fixed_small _ ((Levy.size_mono hsub).trans_lt ((card_range_le f).trans_lt ((mk_le_aleph0 (α := ULift.{u} Bool)).trans_lt hu)))
  intro z hz
  rcases ZFSet.mem_insert_iff.1 hz with h|h
  · obtain rfl : z = x := Subtype.ext h
    exact hx
  · obtain rfl : z = y := Subtype.ext (ZFSet.mem_singleton.1 h)
    exact hy

theorem fixed_pair (hu : ℵ₀ < κ) (x y : W)
    (hx : (j.image x).1.ForcesEq (check x.1) p) (hy : (j.image y).1.ForcesEq (check y.1) p) :
    (j.image ⟨ZFSet.pair x.1 y.1,j.source.pairCode_mem x.2 y.2⟩).1.ForcesEq (check (ZFSet.pair x.1 y.1)) p := by
  let l : W := ⟨{x.1},j.source.insert_mem x.2 j.source.empty_mem⟩
  let r : W := ⟨{x.1,y.1},j.source.pair_mem x.2 y.2⟩
  have hl : (j.image l).1.ForcesEq (check l.1) p := by
    simpa only [ZFSet.pair_eq_singleton,l] using j.fixed_doubleton hu x x hx hx
  exact j.fixed_doubleton hu l r hl (j.fixed_doubleton hu x y hx hy)

end
end Forcing.ForcedEmbedding

namespace Threading.Material
open Set Cardinal FirstOrder Extraction Extraction.InternalSets Forcing Forcing.SetFormula
universe u
noncomputable section
variable {κ : Cardinal.{u}} {W : Set ZFSet.{u}} {Q : Type u} [Preorder Q] [OrderTop Q] {p : Q}
variable {A : Type u} [AddCommGroup A] (j : ForcedEmbedding W κ Q p) (hu : ℵ₀ < κ)
variable (c : A ↪ ZFSet.{u}) (hc : ∀ a, c a ∈ Levy.ordinalSet κ)

include j in
private theorem mem_ord_source {x : ZFSet.{u}} (h : x ∈ Levy.ordinalSet κ) : x ∈ W :=
  j.source.transitive (show Levy.ordinalSet κ ∈ W by rw [Levy.ordinalSet,range_eq_subsetCode]; exact j.kappa_mem) h

omit [AddCommGroup A] in
include hu hc in
private theorem forced_fixed_tag (a b x : κ.ord.toType) (v : A) (h : tag (ordinalValue a) (ordinalValue b)
    (ordinalValue x) (c v) ∈ W) :
    (j.image ⟨_,h⟩).1.ForcesEq (check (tag (ordinalValue a) (ordinalValue b) (ordinalValue x) (c v))) p := by
  let l : W := ⟨ZFSet.pair (vertex κ a) (vertex κ b),j.source.pairCode_mem (j.ord a).2 (j.ord b).2⟩
  let z : W := ⟨c v,mem_ord_source j (hc v)⟩
  let r : W := ⟨ZFSet.pair (vertex κ x) z.1,j.source.pairCode_mem (j.ord x).2 z.2⟩
  exact j.fixed_pair hu l r
    (j.fixed_pair hu (j.ord a) (j.ord b) (j.fixed a _) (j.fixed b _))
    (j.fixed_pair hu (j.ord x) z (j.fixed x _) (j.fixed_of_mem_ordinal (hc v)))

include hu hc in
theorem forced_fixed_code (s : Approx κ.ord.toType A) (hs : s.code (entryCoding c) ∈ W) :
    (j.image ⟨_,hs⟩).1.ForcesEq (check (s.code (entryCoding c))) p := by
  apply j.fixed_small _ (size_code hu c s)
  rintro ⟨z,hz⟩ h
  obtain ⟨i,_,hi⟩ := mem_subsetCode.1 h
  change entryCoding c i = z at hi
  subst z
  cases i with
  | inl a =>
    let e : W := ⟨∅,j.source.empty_mem⟩
    have h0 := (Levy.ordinalSet_isOrdinal κ).mem_trans ZFSet.omega_zero (Levy.omega_mem_ordinalSet hu)
    exact j.fixed_pair hu e (j.ord a) (j.fixed_of_mem_ordinal h0) (j.fixed a _)
  | inr s => exact forced_fixed_tag j hu c hc s.a s.b s.x.1 s.value hz

include hu hc in
theorem forced_fixed_group [Countable A] (d : ZFSet.range c ∈ W) (sub : groupSub c ∈ W) :
    (j.image ⟨_,d⟩).1.ForcesEq (check (ZFSet.range c)) p ∧
    (j.image ⟨_,sub⟩).1.ForcesEq (check (groupSub c)) p := by
  constructor
  · apply j.fixed_small _ ((card_range_le c).trans_lt ((mk_le_aleph0 (α := A)).trans_lt hu))
    intro z hz
    obtain ⟨a,ha⟩ := ZFSet.mem_range.1 hz
    exact j.fixed_of_mem_ordinal (ha ▸ hc a)
  · let f (u : A × A) := ZFSet.pair (ZFSet.pair (c u.1) (c u.2)) (c (u.1-u.2))
    apply j.fixed_small _ ((card_range_le f).trans_lt ((mk_le_aleph0 (α := A × A)).trans_lt hu))
    rintro ⟨z,hz⟩ h
    obtain ⟨⟨x,y⟩,he⟩ := ZFSet.mem_range.1 h
    change ZFSet.pair (ZFSet.pair (c x) (c y)) (c (x-y)) = z at he
    subst z
    let z (a : A) : W := ⟨c a,mem_ord_source j (hc a)⟩
    let b : W := ⟨ZFSet.pair (c x) (c y),j.source.pairCode_mem (z x).2 (z y).2⟩
    have fix (a : A) := j.fixed_of_mem_ordinal (x := z a) (hc a)
    exact j.fixed_pair hu b (z (x-y)) (j.fixed_pair hu (z x) (z y) (fix x) (fix y)) (fix (x-y))

end
end Threading.Material
