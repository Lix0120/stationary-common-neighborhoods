import StationaryPH.Forcing.ModelSetOperations

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {W : Set ZFSet.{u}} {K : Type u}

/-- The graph of every term with parameters is definable by a membership formula. -/
theorem ZFCMinus.termFormula (M : ZFCMinus W) {v f : K → ZFSet.{u}} (hv : ∀ i, v i ∈ W) (h : Term W v f) :
    TermFormula (fun i => ⟨v i,hv i⟩) f := by
  induction h with
  | input => exact TermFormula.input _
  | param hh => exact TermFormula.constant _ ⟨_,hh⟩
  | pair _ _ ih jh => exact ih.binary jh (pairOperation M)
  | upair _ _ ih jh => exact ih.binary jh (upairOperation M)
  | union _ _ ih jh => exact ih.binary jh (unionOperation M)
  | diff _ _ ih jh => exact ih.binary jh (diffOperation M)
  | insert _ _ ih jh => exact ih.binary jh (insertOperation M)
  | first _ ih => exact ih.binary ih (coordOperation M false)
  | second _ ih => exact ih.binary ih (coordOperation M true)
  | app _ _ ih jh => exact (ih.binary jh (fiberOperation M false)).binary ih (sUnionOperation M)
  | inv _ _ ih jh => exact (ih.binary jh (fiberOperation M true)).binary ih (sUnionOperation M)
  | fiber _ _ ih jh => exact ih.binary jh (fiberOperation M false)

private theorem sameInput {v f : K → ZFSet.{u}} (t : Term W v f) {i j : K} (h : v i = v j) : f i = f j := by
  induction t with
  | input => exact h
  | param => rfl
  | pair _ _ ih jh | upair _ _ ih jh | union _ _ ih jh | diff _ _ ih jh | insert _ _ ih jh |
    app _ _ ih jh | inv _ _ ih jh | fiber _ _ ih jh => simp only [ih,jh]
  | first _ ih | second _ ih => simp only [ih]

theorem ZFCMinus.termImage_mem (M : ZFCMinus W) {v f : K → ZFSet.{u}} (hv : ZFSet.range v ∈ W)
    (t : Term W v f) : ZFSet.range f ∈ W := by
  let a : W := ⟨ZFSet.range v,hv⟩
  let i (z : a.val.toSet) := (ZFSet.mem_range.1 z.prop).choose
  have hi (z : a.val.toSet) : v (i z) = z.val := (ZFSet.mem_range.1 z.prop).choose_spec
  have hW (k : K) := M.transitive hv (ZFSet.mem_range.2 ⟨k,rfl⟩)
  obtain ⟨hf,P,ρ,φ,hφ⟩ := M.termFormula hW t
  let F (z : a.val.toSet) : W := ⟨f (i z),hf _⟩
  have hR := replacement M.transitive M.toSeparation M.toCollection φ ρ a F (by
    intro z y
    have he : (⟨z.val,M.transitive hv z.prop⟩ : W) = ⟨v (i z),hW _⟩ := Subtype.ext (hi z).symm
    rw [he]
    exact (hφ (i z) y).trans ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩)
  have he : ZFSet.range (fun z => (F z).val) = ZFSet.range f := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_range,ZFSet.mem_range]
    refine ⟨fun ⟨x,h⟩ => ⟨i x,h⟩,?_⟩
    rintro ⟨x,rfl⟩
    let b : a.val.toSet := ⟨v x,ZFSet.mem_range.2 ⟨x,rfl⟩⟩
    exact ⟨b,sameInput t (hi b)⟩
  exact he ▸ hR

private def slice (a b : ZFSet.{u}) : ZFSet.{u} := ZFSet.range (fun y : b.toSet => ZFSet.pair a y.val)

private theorem slice_mem (M : ZFMinus W) (a b : W) : slice a.val b.val ∈ W := by
  apply replacement M.transitive M.toSeparation M.toCollection
    (isPair (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr ())) (Sum.inl ())) (fun _ : Unit => a) b
    (fun x => ⟨ZFSet.pair a.val x.val,M.pairCode_mem a.prop (M.transitive b.prop x.prop)⟩)
  intro x y
  exact (realize_isPair M.transitive _ _ _ _).trans ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

theorem ZFMinus.prod_mem (M : ZFMinus W) {x y : ZFSet.{u}} (hx : x ∈ W) (hy : y ∈ W) :
    ZFSet.prod x y ∈ W := by
  let b : W := ⟨y,hy⟩
  let S (a : x.toSet) : W := ⟨slice a.val y,slice_mem M ⟨a.val,M.transitive hx a.prop⟩ b⟩
  let φ : Fml (Unit ⊕ (Unit ⊕ Unit)) := allSets fun i t => (isMem t (i (Sum.inr (Sum.inl ())))).iff
    (exIn (i (Sum.inr (Sum.inr ()))) fun j z => isPair (j t) (j (i (Sum.inl ()))) z)
  have hs := replacement M.transitive M.toSeparation M.toCollection φ (fun _ => b) ⟨x,hx⟩ S (by
    intro a v
    simp only [φ,realize_allSets,Language.Formula.realize_iff,realize_isMem,realize_exIn M.transitive,
      realize_isPair M.transitive,extend,Sum.elim_inl,Sum.elim_inr,exists_prop]
    have H (z : W) : (∃ w ∈ b.val, z.val = ZFSet.pair a.val w) ↔ z.val ∈ (S a).val := by
      change _ ↔ z.val ∈ ZFSet.range _
      rw [ZFSet.mem_range]
      exact ⟨fun ⟨w,hw,h⟩ => ⟨⟨w,hw⟩,h.symm⟩,fun ⟨w,h⟩ => ⟨w.val,w.prop,h.symm⟩⟩
    simp only [H]
    exact ⟨fun h => Subtype.ext (ext_on (fun _ => M.transitive v.prop) (fun _ => M.transitive (S a).prop) h),fun h _ => h ▸ Iff.rfl⟩)
  have he : ZFSet.sUnion (ZFSet.range (fun a => (S a).val)) = ZFSet.prod x y := by
    apply ZFSet.ext; intro z
    rw [ZFSet.mem_sUnion,ZFSet.mem_prod]
    constructor
    · rintro ⟨t,ht,hz⟩
      obtain ⟨a,rfl⟩ := ZFSet.mem_range.1 ht
      have hz' : z ∈ ZFSet.range (fun b : y.toSet => ZFSet.pair a.val b.val) := hz
      obtain ⟨b,hb⟩ := ZFSet.mem_range.1 hz'
      exact ⟨a.val,a.prop,b.val,b.prop,hb.symm⟩
    · rintro ⟨a,ha,b,hb,rfl⟩
      exact ⟨(S ⟨a,ha⟩).val,ZFSet.mem_range.2 ⟨⟨a,ha⟩,rfl⟩,
        (ZFSet.mem_range (f := fun b : y.toSet => ZFSet.pair a b.val)).2 ⟨⟨b,hb⟩,rfl⟩⟩
  exact he ▸ M.union_mem hs

theorem ZFCMinus.prod_mem (M : ZFCMinus W) {x y : ZFSet.{u}} (hx : x ∈ W) (hy : y ∈ W) :
    ZFSet.prod x y ∈ W := M.toZFMinus.prod_mem hx hy

theorem ZFMinus.graphRange_mem (M : ZFMinus W) {r : ZFSet.{u}} (hr : r ∈ W) : graphRange r ∈ W := by
  apply M.toSeparation.sep_mem M.transitive (exSets fun i x => hasEdge (i (Sum.inr ())) x (i (Sum.inl ())))
    (fun _ : Unit => ⟨r,hr⟩) (M.union_mem (M.union_mem hr))
  intro z _
  simp only [realize_exSets,realize_hasEdge M.transitive,extend,Sum.elim_inr,Sum.elim_inl]
  exact ⟨fun ⟨a,h⟩ => ⟨a.val,h⟩,fun ⟨a,h⟩ => ⟨⟨a,(coordinates_mem M.transitive hr h).1⟩,h⟩⟩

private theorem atomicSeparation (M : ZFCMinus W) {v f g : K → ZFSet.{u}} (hv : ZFSet.range v ∈ W)
    (tf : Term W v f) (tg : Term W v g) (R : ZFSet.{u} → ZFSet.{u} → Prop)
    (rel : ∀ {α : Type}, α → α → Fml α)
    (hrel : ∀ {α : Type} (ρ : α → W) (a b : α), (rel a b).Realize ρ ↔ R (ρ a).val (ρ b).val) :
    subsetCode v {i | R (f i) (g i)} ∈ W := by
  have hF : graph v f ∈ W := M.termImage_mem hv (.pair .input tf)
  have hG : graph v g ∈ W := M.termImage_mem hv (.pair .input tg)
  let F : W := ⟨graph v f,hF⟩
  let G : W := ⟨graph v g,hG⟩
  let φ : Fml (Unit ⊕ Bool) := exSets fun i a => exSets fun j b =>
    hasEdge (j (i (Sum.inr true))) (j (i (Sum.inl ()))) (j a) ⊓
    hasEdge (j (i (Sum.inr false))) (j (i (Sum.inl ()))) b ⊓ rel (j a) b
  let pred (z : ZFSet.{u}) := ∃ k, v k = z ∧ R (f k) (g k)
  have h := M.toSeparation.sep_mem M.transitive φ (Bool.rec G F) hv pred (by
    intro z _
    simp only [φ,realize_exSets,Language.Formula.realize_inf,realize_hasEdge M.transitive,hrel,extend,Sum.elim_inr,Sum.elim_inl]
    constructor
    · rintro ⟨a,b,⟨ha,hb⟩,hr⟩
      obtain ⟨j,hj,hf⟩ := pair_mem_graph.mp ha
      obtain ⟨k,hk,hg⟩ := pair_mem_graph.mp hb
      exact ⟨j,hj,by rwa [hf,sameInput tg (hj.trans hk.symm),hg]⟩
    · rintro ⟨k,hk,hr⟩
      have ha : ZFSet.pair z.val (f k) ∈ graph v f := pair_mem_graph.mpr ⟨k,hk,rfl⟩
      have hb : ZFSet.pair z.val (g k) ∈ graph v g := pair_mem_graph.mpr ⟨k,hk,rfl⟩
      exact ⟨⟨f k,(coordinates_mem M.transitive hF ha).2⟩,⟨g k,(coordinates_mem M.transitive hG hb).2⟩,⟨ha,hb⟩,hr⟩)
  have he : (ZFSet.range v).sep pred = subsetCode v {i | R (f i) (g i)} := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_sep,mem_subsetCode]
    exact ⟨fun ⟨_,i,hi,hR⟩ => ⟨i,hR,hi⟩,fun ⟨i,hR,hi⟩ => ⟨ZFSet.mem_range.2 ⟨i,hi⟩,i,hi,hR⟩⟩
  exact he ▸ h

/-- Separation and Replacement for the set operations and terms of §3.1 inside a transitive
model of ZFC without Power Set. -/
theorem ZFCMinus.separationReplacement (M : ZFCMinus W) : SeparationReplacement W :=
  { transitive := M.transitive, diff_mem := M.diff_mem, pair_mem := M.pair_mem, sUnion_mem := M.union_mem,
    range_mem := M.toZFMinus.graphRange_mem, prod_mem := M.prod_mem, image_mem := M.termImage_mem,
    sep_mem := fun h f g => atomicSeparation M h f g (· ∈ ·) isMem realize_isMem,
    sep_eq := fun h f g => atomicSeparation M h f g (· = ·) isEq realize_isEq }

end
end Forcing.SetFormula
