import StationaryPH.Square.ProjectingHulls

namespace Square.Jensen
open Set Function
universe u
noncomputable section

namespace Projection

abbrev add {ι : Type} {T : Type*} (v : ι → T) (x : T) : Option ι → T := fun i => i.elim x v

/-- A Σ₁ partial function with domain contained in a member of Jα and range Jα. -/
def BoundedSurjection (α : Ordinal.{u}) : Prop :=
  ∃ (n : ℕ) (R : SigmaDef.Pred.{u} (Option (Option (Fin n)))), SigmaDef R ∧
    ∃ (p : Fin n → (level α).toSet) (d : (level α).toSet),
      (∀ x y z : (level α).toSet, x.1 ∈ d.1 → R α ∅ (add (add p x) y) →
        R α ∅ (add (add p x) z) → y = z) ∧
      ∀ y : (level α).toSet, ∃ x : (level α).toSet, x.1 ∈ d.1 ∧ R α ∅ (add (add p x) y)

/-- All Σ₁ subsets of Jα, allowing parameters from Jα, are amenable. -/
def AllAmenable (α : Ordinal.{u}) : Prop :=
  ∀ (n : ℕ) (P : SigmaDef.Pred.{u} (Option (Fin n))), SigmaDef P → ∀ p : Fin n → (level α).toSet,
    Amenable (level α).toSet {z | ∃ x : (level α).toSet, x.1 = z ∧ P α ∅ (add p x)}

theorem AllAmenable.no_bounded_surjection {α : Ordinal.{u}} (am : AllAmenable α) : ¬ BoundedSurjection α := by
  rintro ⟨n,R,hR,p,d,unique,onto⟩
  let notMem : PredicateDelta (Option (Option (Fin n))) := .pure (.neg (.mem (some none) none))
  let D := (hR.conj (SigmaDef.ofDelta.{u} notMem)).ex
  let E := {z : ZFSet.{u} | ∃ x : (level α).toSet, x.1 = z ∧ ∃ y : (level α).toSet,
    R α ∅ (add (add p x) y) ∧ x.1 ∉ y.1}
  have hE : d.1.sep (· ∈ E) ∈ level α := am n _ D p d.1 d.2
  let e : (level α).toSet := ⟨_,hE⟩
  obtain ⟨x,hx,hxe⟩ := onto e
  have hf : x.1 ∈ e.1 ↔ x.1 ∉ e.1 := by
    change x.1 ∈ d.1.sep (· ∈ E) ↔ _
    nth_rw 1 [ZFSet.mem_sep]
    constructor
    · rintro ⟨_,v,ev,y,hr,hn⟩
      have eq : v = x := Subtype.ext ev
      subst v
      exact unique x y e hx hr hxe ▸ hn
    · exact fun h => ⟨hx,x,rfl,e,hxe,h⟩
  exact not_iff_self hf.symm

private def evaluation (α : Ordinal.{u}) (A : Set ZFSet.{u}) (a x y : (level α).toSet) : Prop :=
  ∃ d : (level α).toSet, Skolem.matrix.{u}.eval A (env (env ![a.1,x.1] y.1) d.1)

private theorem evaluation_unique {α : Ordinal.{u}} {A : Set ZFSet.{u}} {a x y z : (level α).toSet}
    (h : evaluation α A a x y) (h' : evaluation α A a x z) : y = z := by
  have H := PredicateDelta.uniformize Skolem.universal.{u} A α ![a,x]
  have e : (fun i => ((![a,x] : Fin 2 → (level α).toSet) i).1) = ![a.1,x.1] := by
    funext i; fin_cases i <;> rfl
  rw [e] at H
  obtain ⟨d,hd⟩ := H.1 y h
  exact (H.2 ⟨y,d,hd⟩).unique h h'

/-- A bounded Skolem image equal to Jα gives a Σ₁ partial surjection onto Jα. -/
theorem of_image_eq {γ α : Ordinal.{u}} (lt : γ < α)
    (eq : Skolem.image ∅ α (level γ).toSet = (level α).toSet) : BoundedSurjection α := by
  let V := Option (Option (Fin 0))
  let a : Fin 2 → V ⊕ Fin 2 := fun i => Sum.inl (![none,some none] i)
  let b : Fin 2 → V ⊕ Fin 2 := Sum.inr
  let R := ((SigmaDef.pair.{u} (a 1) (b 0) (b 1)).conj (SigmaDef.graphAt (b 0) (b 1) (a 0))).exTuple
  refine ⟨0,_,R,Fin.elim0,⟨level γ,level_mem_level lt⟩,?_,?_⟩
  · rintro x y z _ ⟨f,ep,he⟩ ⟨g,ep',he'⟩
    change x.1 = ZFSet.pair (f 0).1 (f 1).1 at ep
    change x.1 = ZFSet.pair (g 0).1 (g 1).1 at ep'
    obtain ⟨eq1,eq2⟩ := ZFSet.pair_inj.1 (ep.symm.trans ep')
    change evaluation α ∅ (f 0) (f 1) y at he
    change evaluation α ∅ (g 0) (g 1) z at he'
    rw [show g 0 = f 0 from Subtype.ext eq1.symm,show g 1 = f 1 from Subtype.ext eq2.symm] at he'
    exact evaluation_unique he he'
  · intro y
    obtain ⟨k,t,y',ht,hk,ey⟩ : y.1 ∈ Skolem.image ∅ α (level γ).toSet := by rw [eq]; exact y.2
    have hkγ : Extraction.InternalSets.natCode k ∈ level γ := Expression.natCode_mem_closed (level_closed γ) ⟨t.1,ht⟩ k
    let m : (level α).toSet := ⟨Extraction.InternalSets.natCode k,level_mono lt.le hkγ⟩
    let z := ZFSet.pair m.1 t.1
    have hz : z ∈ level γ := Closed.pairCode (level_closed _) hkγ ht
    have e : y' = y := Subtype.ext ey
    subst y'
    exact ⟨⟨z,level_mono lt.le hz⟩,hz,![m,t],rfl,Skolem.value_eq_some.1 hk⟩

end Projection
end
end Square.Jensen
