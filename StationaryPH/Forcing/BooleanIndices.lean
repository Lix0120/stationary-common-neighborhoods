import StationaryPH.Forcing.BooleanRows
import StationaryPH.Forcing.HereditaryExtension

namespace Forcing
open Set Cardinal FirstOrder Extraction Extraction.InternalSets SetFormula
universe u
noncomputable section

namespace SetFormula
variable {M : Set ZFSet.{u}} {I R : Type u} [Preorder R] [OrderTop R] {w : R → ZFSet.{u}} {α : Type}

theorem checkedRelation_mem (m : PosetIn M w) (modM : ZFCMinus M) (hw : Function.Injective w)
    {d : I → ZFSet.{u}} (hd : Function.Injective d) (hD : ZFSet.range d ∈ M)
    (φ : Fml (α ⊕ Unit)) (a : α → internalNames M w) :
    subsetCode (prodCode d w) {p | Holds (internalNames M w) φ
      (addArg a (m.checkInternal modM ⟨d p.1,modM.transitive hD (ZFSet.mem_range.2 ⟨_,rfl⟩)⟩)) p.2} ∈ M := by
  let E := {p : I × R | Holds (internalNames M w) φ (addArg a (m.checkInternal modM
    ⟨d p.1,modM.transitive hD (ZFSet.mem_range.2 ⟨_,rfl⟩)⟩)) p.2}
  let v := prodCode d w
  have hv := prodCode_injective hd hw
  have hV : ZFSet.range v ∈ M := by rw [show v = _ from rfl,range_prodCode]; exact modM.prod_mem hD m.carrier
  let f : Fml (Unit ⊕ (α ⊕ Fin 4)) := exSets fun i x => exSets fun j p =>
    isPair (j (i (.inl ()))) (j x) p ⊓ checkForcing φ (j x) (j (i (.inr (.inr 0)))) (j (i (.inr (.inr 1))))
      (j (i (.inr (.inr 2)))) p (fun k => j (i (.inr (.inl k))))
  let env := checkArgs m a ⟨_,hD⟩
  have he : (ZFSet.range v).sep (fun z => ∃ i ∈ E, v i = z) = subsetCode v E := by
    apply ZFSet.ext; intro z
    rw [ZFSet.mem_sep,mem_subsetCode]
    exact ⟨And.right,fun h => ⟨ZFSet.mem_range.2 ⟨h.choose,h.choose_spec.2⟩,h⟩⟩
  rw [← he]
  apply modM.toSeparation.sep_mem modM.transitive f env hV
  intro z hz
  obtain ⟨⟨k,q⟩,hp⟩ := ZFSet.mem_range.1 hz
  let ρ := Sum.elim (fun _ : Unit => z) env
  change f.Realize ρ ↔ _
  simp only [f,realize_exSets,Language.Formula.realize_inf,realize_isPair modM.transitive,extend,Sum.elim_inl,Sum.elim_inr]
  let x : M := ⟨d k,modM.transitive hD (ZFSet.mem_range.2 ⟨_,rfl⟩)⟩
  let p : M := ⟨w q,m.conditions q⟩
  have eval := realize_checkForcing m modM hw φ (Sum.inl (Sum.inr ()))
    (.inl (.inl (.inr (.inr 0)))) (.inl (.inl (.inr (.inr 1)))) (.inl (.inl (.inr (.inr 2)))) (.inr ())
    (fun k => .inl (.inl (.inr (.inl k)))) (extend (extend ρ x) p) a q rfl rfl rfl rfl (fun _ => rfl)
  constructor
  · rintro ⟨y,t,hy,H⟩
    obtain ⟨h₁,h₂⟩ := ZFSet.pair_inj.1 (hp.trans hy)
    obtain rfl : x = y := Subtype.ext h₁
    obtain rfl : p = t := Subtype.ext h₂
    exact ⟨(k,q),eval.1 H,hp⟩
  · rintro ⟨s,hs,hv'⟩
    obtain rfl : s = (k,q) := hv (hv'.trans hp.symm)
    exact ⟨x,p,hp.symm,eval.2 hs⟩

end SetFormula
namespace BooleanLift
variable {κ : Cardinal.{u}} {M N : Set ZFSet.{u}} {P Q R : Type u}
    [PartialOrder P] [OrderTop P] [PartialOrder Q] [OrderTop Q] [PartialOrder R] [OrderTop R]
    (A : BooleanLift κ M N P Q R)

theorem checkedPositives {I : Type u} {d : I → ZFSet.{u}} (hd : Function.Injective d) (hD : ZFSet.range d ∈ N)
    {α : Type} (φ : Fml (α ⊕ Unit)) (a : α → A.names) :
    subsetCode d {i | A.positive φ (addArg a (A.checkIn ⟨d i,A.model.transitive hD (ZFSet.mem_range.2 ⟨_,rfl⟩)⟩))} ∈ A.NG := by
  let v := prodCode d A.r
  let E := {p : I × R | Holds A.names φ (addArg a (A.checkIn
    ⟨d p.1,A.model.transitive hD (ZFSet.mem_range.2 ⟨_,rfl⟩)⟩)) p.2}
  have hE := checkedRelation_mem A.pR A.model A.hr hd hD φ a
  have hNV := ground_subset_extension A.model (A.pP.conditions ⊤) (A.generic.top_mem A.pP)
  have hG : subsetCode A.w A.G ∈ A.NG :=
    ⟨genericTags.toName A.w,A.model.genericCode_mem A.w (A.pP.conditions ⊤) A.pP.carrier,val_generic _ _ (A.generic.top_mem A.pP)⟩
  let b (s : E) := v s.1
  let F (s : E) := prodCode A.w A.v (A.π s.1.2)
  have he : Term A.NG b F := by
    have term := Term.app (.param (hNV A.iso_mem)) (Term.input (W := A.NG) (v := b)).second
    have ev (s : E) : valueAt (graph A.r (prodCode A.w A.v ∘ A.π)) (A.r s.1.2) = F s := valueAt_graph A.hr _
    simpa only [b,v,prodCode,secondCoord_pair,ev] using term
  have ht := restrict_image_eq (S := E) d Prod.fst (fun s => (A.π s.2).1 ∈ A.G)
    (fun s => firstCoord (F s)) (fun s => firstCoord (b s)) (subsetCode A.w A.G)
    (fun s => by change firstCoord (ZFSet.pair _ _) ∈ _ ↔ _; rw [firstCoord_pair]; exact val_mem_subsetCode A.hw)
    (fun s => firstCoord_pair _ _)
  have hm := restrict_image (a := b) A.modelNG.separationReplacement (hNV hE) he.first (.first .input) hG
  rw [ht] at hm
  have hS : {i | ∃ s ∈ E, (A.π s.2).1 ∈ A.G ∧ s.1 = i} = {i | A.positive φ (addArg a (A.checkIn
      ⟨d i,A.model.transitive hD (ZFSet.mem_range.2 ⟨_,rfl⟩)⟩))} := by
    ext i
    exact ⟨fun ⟨⟨j,r⟩,hr,hg,hj⟩ => hj ▸ ⟨r,hg,hr⟩,fun ⟨r,hg,hr⟩ => ⟨(i,r),hr,hg,rfl⟩⟩
  exact hS ▸ hm

/-- Lemma 5.3(2) without a second generic. Whether some (p,q) with p ∈ G forces
κ ∈ j(σ)(ξ) is determined by a fixed ground relation and G. -/
theorem null_indices (hs : SameSubsets (vertex κ) A.W A.NG) (f : κ.ord.toType → A.algebra)
    (hf : graph (vertex κ) (fun i => subsetCode (vertex κ) (f i).1) ∈ A.W) :
    subsetCode (vertex κ) {i | f i ∈ A.ideal} ∈ A.W := by
  let F : A.W := ⟨_,hf⟩
  let a : Bool → A.names := Bool.rec A.seedCheck (A.name F)
  let t : Fin 3 → Bool ⊕ Unit := ![.inl false,.inl true,.inr ()]
  let φ := (memEval (0 : Fin 3) 1 2).relabel t
  have hd : ZFSet.range (vertex κ) ∈ N := by rw [range_eq_subsetCode]; exact A.kappaN
  let x (i : κ.ord.toType) : N := ⟨_,A.vertexN i⟩
  let S := {i | A.positive φ (addArg a (A.checkIn (x i)))}
  have hS : subsetCode (vertex κ) S ∈ A.NG := A.checkedPositives ordinalValue_injective hd φ a
  have he (i : κ.ord.toType) : (addArg a (A.checkIn (x i))) ∘ t = A.evalArgs (A.name F) (x i) := by
    funext j; fin_cases j <;> rfl
  have hiff (i : κ.ord.toType) : f i ∉ A.ideal ↔ i ∈ S := by
    have hx := A.fixed i (A.vertexM i)
    have heval : valueAt F.1 (vertex κ i) = (A.subsetVal (f i)).1 := valueAt_graph ordinalValue_injective i
    change A.seedValue (f i) ≠ ⊥ ↔ _
    rw [A.value_row F _ ⟨_,A.vertexM i⟩ hx heval,A.toPartialProduct.assertion_positive]
    apply exists_congr; intro q
    apply and_congr_right; intro _
    exact ((holds_relabel (memEval (0 : Fin 3) 1 2) t _ q).trans (he i ▸ Iff.rfl)).symm
  have hset : {i | f i ∈ A.ideal} = Set.univ \ S := by
    ext i; simp only [mem_setOf_eq,mem_diff,mem_univ,true_and]
    exact not_not.symm.trans (not_congr (hiff i))
  rw [hset,subsetCode_diff ordinalValue_injective]
  exact A.modelW.separationReplacement.diff_mem A.kappaW ((hs S).2 hS)

end BooleanLift
end
end Forcing
