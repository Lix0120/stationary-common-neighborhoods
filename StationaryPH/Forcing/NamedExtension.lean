import StationaryPH.Forcing.NamedModel
import StationaryPH.Forcing.BooleanLift

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {Q : Type u} [Preorder Q] {α : Type}

/-- Replacing a family of names by names locally forced equal to its members preserves forcing. -/
theorem forces_of_local_representatives {T U : Set (Name Q)} (i : T → U) (hi : ∀ x, (i x).1 = x.1)
    (p : Q) (cover : ∀ (x : U) (q : Q), q ≤ p → ∃ r ≤ q, ∃ c : T, (i c).1.ForcesEq x.1 r)
    {n : ℕ} (φ : setLanguage.BoundedFormula α n) (a : α → T) (s : Fin n → T) (q : Q) (hq : q ≤ p) :
    Forces T φ a s q ↔ Forces U φ (i ∘ a) (i ∘ s) q := by
  have term (z : setLanguage.Term (α ⊕ Fin n)) : nameOf (i ∘ a) (i ∘ s) z = nameOf a s z := by
    unfold nameOf; rcases varOf z with k|k <;> exact hi _
  induction φ generalizing q with
  | falsum => rfl
  | equal z w => simp only [Forces,term]
  | rel R z => cases R; simp only [Forces,term]
  | imp φ ψ ih jh =>
    apply forall_congr'; intro r; apply forall_congr'; intro hr
    exact imp_congr (ih s r (hr.trans hq) term) (jh s r (hr.trans hq) term)
  | @all n φ ih =>
    have go (c : T) (r : Q) (hr : r ≤ p) :
        Forces T φ a (Fin.snoc s c) r ↔ Forces U φ (i ∘ a) (Fin.snoc (i ∘ s) (i c)) r := by
      have comp : i ∘ Fin.snoc s c = Fin.snoc (i ∘ s) (i c) :=
        funext (fun j => Fin.lastCases (by simp) (fun k => by simp) j)
      rw [← comp]; apply ih _ _ hr
      intro z; unfold nameOf; rcases varOf z with k|k <;> exact hi _
    constructor
    · intro H x
      apply forces_of_dense; intro r hr
      obtain ⟨t,ht,c,hc⟩ := cover x r (hr.trans hq)
      have F := (go c t (ht.trans (hr.trans hq))).1 (forces_mono _ φ _ _ (ht.trans hr) (H c))
      refine ⟨t,ht,(forces_congr φ _ _ _ _ t (fun _ => Name.forcesEq_refl _ _) ?_).1 F⟩
      intro j; exact Fin.lastCases (by simpa using hc) (fun k => by simp [Name.forcesEq_refl]) j
    · intro H c
      exact (go c q hq).2 (H (i c))

variable [OrderTop Q] {N : Set ZFSet.{u}} [Small.{u} N] {w : Q → ZFSet.{u}}

private abbrev Code (N : Set ZFSet.{u}) [Small.{u} N] (w : Q → ZFSet.{u}) :=
  {i : Shrink.{u} N // ∃ τ : internalNames N w, τ.1.code w = ((equivShrink N).symm i).1}

private def representative (i : Code N w) : internalNames N w := i.2.choose

/-- The name for the extension of a transitive set model. -/
def extensionName (N : Set ZFSet.{u}) [Small.{u} N] (w : Q → ZFSet.{u}) : Name Q :=
  .mk (Code N w) (fun i => (representative i).1) (fun _ => ⊤)

theorem forcesMem_extensionName (hw : Function.Injective w) (τ : internalNames N w) (q : Q) :
    τ.1.ForcesMem (extensionName N w) q := by
  let z : N := ⟨τ.1.code w,τ.2⟩
  let i : Code N w := ⟨equivShrink N z,τ,by simp [z]⟩
  have eqn : (representative i).1.code w = τ.1.code w := by
    change i.2.choose.1.code w = _
    simpa only [i,Equiv.symm_apply_apply,z] using i.2.choose_spec
  exact fun r _ => ⟨r,le_rfl,i,le_top,Name.forcesEq_of_code_eq hw _ _ eqn.symm r⟩

theorem extensionName_transitive (hw : Function.Injective w) (n : Transitive N) (a b : Name Q)
    (q : Q) (ha : a.ForcesMem (extensionName N w) q) (hb : b.ForcesMem a q) :
    b.ForcesMem (extensionName N w) q := by
  apply Name.forcesMem_of_dense; intro r hr
  obtain ⟨t,ht,i,_,he⟩ := ha r hr
  let c := representative i
  have hbc : b.ForcesMem c.1 t := Name.forcesMem_congr (Name.forcesEq_refl _ _) he (Name.forcesMem_mono (ht.trans hr) hb)
  obtain ⟨s,hs,j,_,hchild⟩ := Name.forcesMem_iff.1 hbc t le_rfl
  have child {x : Name Q} (hx : x ∈ internalNames N w) (j : x.index) : x.child j ∈ internalNames N w := by
    cases x with | mk I a d => exact hereditaryNames_of_transitive N w n I a d hx j
  refine ⟨s,hs.trans ht,Name.forcesMem_congr (Name.forcesEq_symm hchild) (Name.forcesEq_refl _ _) ?_⟩
  exact forcesMem_extensionName hw ⟨_,child c.2 j⟩ s

theorem forces_extensionName_iff (hw : Function.Injective w) {n : ℕ}
    (φ : Fml (Fin n)) (a : Fin n → internalNames N w) (p : Q) :
    Holds (internalNames N w) φ a p ↔ Holds (modelNames (extensionName N w) p) φ
      (fun j => ⟨(a j).1,forcesMem_extensionName hw (a j) p⟩) p := by
  let i (x : internalNames N w) : modelNames (extensionName N w) p := ⟨x.1,forcesMem_extensionName hw x p⟩
  have cover (x : modelNames (extensionName N w) p) (q : Q) (hq : q ≤ p) :
      ∃ r ≤ q, ∃ c : internalNames N w, (i c).1.ForcesEq x.1 r := by
    obtain ⟨r,hr,j,_,he⟩ := x.2 q hq; exact ⟨r,hr,representative j,Name.forcesEq_symm he⟩
  have H := forces_of_local_representatives i (fun _ => rfl) p cover φ a Fin.elim0 p le_rfl
  have empty : i ∘ (Fin.elim0 : Fin 0 → internalNames N w) = Fin.elim0 := funext (fun j => j.elim0)
  rw [empty] at H; exact H

end
end Forcing.SetFormula
