import StationaryPH.Forcing.LiftGeneric
import StationaryPH.Forcing.ModelOperations
import Mathlib.Tactic.FinCases

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
variable {P K : Type u} {M : Set ZFSet.{u}} {w : P → ZFSet.{u}}

/-- Internal Replacement for the map from ground sets to their check-name codes. -/
theorem ZFCMinus.checkImage_mem [Top P] (modM : ZFCMinus M) (htop : w ⊤ ∈ M)
    (v : K → ZFSet.{u}) (hd : ZFSet.range v ∈ M) :
    ZFSet.range (fun a => (check (v a)).code w) ∈ M := by
  let d : M := ⟨ZFSet.range v,hd⟩
  let φ : Fml (Unit ⊕ (Unit ⊕ Unit)) := isCheck (Sum.inl ()) (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr ()))
  let f (a : d.val.toSet) : M := ⟨(check a.1).code w,modM.checkCode_mem w htop (modM.transitive hd a.2)⟩
  have hm := replacement modM.transitive modM.toSeparation modM.toCollection φ (fun _ => ⟨w ⊤,htop⟩) d f (by
    intro a y
    rw [Subtype.ext_iff]
    apply realize_isCheck_iff modM _ _ _ _ w rfl)
  have he : ZFSet.range (fun a => (f a).1) = ZFSet.range (fun a => (check (v a)).code w) := by
    apply ZFSet.ext; intro z; simp only [ZFSet.mem_range]
    constructor
    · rintro ⟨⟨a,ha⟩,he⟩
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 ha
      exact ⟨i,he⟩
    · rintro ⟨i,rfl⟩
      exact ⟨⟨v i,ZFSet.mem_range.2 ⟨i,rfl⟩⟩,rfl⟩
  exact he ▸ hm

/-- The canonical name (3.1) is in a transitive ground model by Separation on
the rectangle of check-name codes and conditions. -/
theorem PosetIn.niceRestriction_mem [Preorder P] [OrderTop P] (m : PosetIn M w) (modM : ZFCMinus M)
    (v : K → ZFSet.{u}) (hd : ZFSet.range v ∈ M) (τ : Name P) (hτ : τ.code w ∈ M)
    (ψ : Fml (Fin 2 ⊕ Fin 3)) (hψ : DefinesForcing m (isMem (0 : Fin 2) 1) ψ) :
    ((niceRestriction τ v).toName v).code w ∈ M := by
  let c (k : K) := (check (v k)).code w
  let U := ZFSet.range c
  let D := ZFSet.range w
  have hU := modM.checkImage_mem (m.conditions ⊤) v hd
  let ρ : Fin 4 → M := ![⟨U,hU⟩,⟨D,m.carrier⟩,⟨τ.code w,hτ⟩,⟨orderCode w,m.order⟩]
  let φ : Fml (Unit ⊕ Fin 4) := exIn (Sum.inr 0) fun i a =>
    exIn (i (Sum.inr 1)) fun j b => isPair (j (i (Sum.inl ()))) (j a) b ⊓
      ψ.relabel (Sum.elim ![j a,j (i (Sum.inr 2))] ![b,j (i (Sum.inr 1)),j (i (Sum.inr 3))])
  let Z := ((niceRestriction τ v).toName v).code w
  have hZ (z : ZFSet) : z ∈ Z ↔ ∃ k p, (check (v k)).ForcesMem τ p ∧ ZFSet.pair (c k) (w p) = z := by
    change z ∈ ZFSet.range _ ↔ _
    rw [ZFSet.mem_range]
    exact ⟨fun ⟨⟨⟨k,p⟩,hp⟩,he⟩ => ⟨k,p,hp,he⟩,fun ⟨k,p,hp,he⟩ => ⟨⟨(k,p),hp⟩,he⟩⟩
  let tag (k : K) : internalNames M w := ⟨check (v k),modM.checkCode_mem w (m.conditions ⊤)
    (modM.transitive hd (ZFSet.mem_range.2 ⟨k,rfl⟩))⟩
  have eval (z : M) (a b : M) (k : K) (p : P) (ha : a.1 = c k) (hb : b.1 = w p) :
      ψ.Realize ((extend (extend (Sum.elim (fun _ : Unit => z) ρ) a) b) ∘
        Sum.elim ![Sum.inl (Sum.inr ()), Sum.inl (Sum.inl (Sum.inr 2))]
          ![Sum.inr (),Sum.inl (Sum.inl (Sum.inr 1)),Sum.inl (Sum.inl (Sum.inr 3))]) ↔
        (check (v k)).ForcesMem τ p := by
    let args : Fin 2 → internalNames M w := ![tag k,⟨τ,hτ⟩]
    have he : (extend (extend (Sum.elim (fun _ : Unit => z) ρ) a) b) ∘
        Sum.elim ![Sum.inl (Sum.inr ()), Sum.inl (Sum.inl (Sum.inr 2))]
          ![Sum.inr (),Sum.inl (Sum.inl (Sum.inr 1)),Sum.inl (Sum.inl (Sum.inr 3))] =
        forcingParameters m args p := by
      funext i; apply Subtype.ext
      rcases i with i | i
      · fin_cases i; exact ha; rfl
      · fin_cases i; exact hb; rfl; rfl
    rw [he]
    exact hψ args p
  have hm := modM.toSeparation.sep_mem modM.transitive φ ρ (modM.separationReplacement.prod_mem hU m.carrier)
    (fun z => z ∈ Z) (by
      intro z _
      simp only [φ,realize_exIn modM.transitive,Language.Formula.realize_inf,realize_isPair modM.transitive,
        Language.Formula.realize_relabel,Sum.elim_inl,Sum.elim_inr]
      rw [hZ]
      constructor
      · rintro ⟨a,ha,b,hb,he,h⟩
        obtain ⟨k,hk⟩ := ZFSet.mem_range.1 ha
        obtain ⟨p,hp⟩ := ZFSet.mem_range.1 hb
        exact ⟨k,p,(eval z ⟨a,modM.transitive hU ha⟩ ⟨b,modM.transitive m.carrier hb⟩ k p hk.symm hp.symm).1 h,
          (congrArg₂ ZFSet.pair hk hp).trans he.symm⟩
      · rintro ⟨k,p,h,he⟩
        exact ⟨c k,ZFSet.mem_range.2 ⟨k,rfl⟩,w p,ZFSet.mem_range.2 ⟨p,rfl⟩,he.symm,
          (eval z ⟨c k,(tag k).2⟩ ⟨w p,m.conditions p⟩ k p rfl rfl).2 h⟩)
  have he : (ZFSet.prod U D).sep (fun z => z ∈ Z) = Z := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_sep]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨k,p,_,rfl⟩ := (hZ z).1 h
    exact ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_range.2 ⟨k,rfl⟩,ZFSet.mem_range.2 ⟨p,rfl⟩⟩
  change Z ∈ M
  exact he ▸ hm

end Forcing.SetFormula
