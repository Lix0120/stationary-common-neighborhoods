import StationaryPH.Forcing.ModelCollapse

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {W : Set ZFSet.{u}} {K : Type u}

def exSets {α : Type} (P : Body α) : Fml α := (allSets (fun i z => (P i z).not)).not

theorem realize_exSets {α : Type} (ρ : α → W) (P : Body α) :
    (exSets P).Realize ρ ↔ ∃ z : W, (P Sum.inl (Sum.inr ())).Realize (extend ρ z) := by
  simp only [exSets,Language.Formula.realize_not,realize_allSets,not_forall,not_not]

/-- A formula with set parameters gives the value of f at the input v. -/
def TermFormula (x : K → W) (f : K → ZFSet.{u}) : Prop :=
  (∀ k, f k ∈ W) ∧ ∃ (P : Type) (ρ : P → W) (φ : Fml (Unit ⊕ (Unit ⊕ P))), ∀ k (y : W),
    φ.Realize (Sum.elim (fun _ => x k) (Sum.elim (fun _ => y) ρ)) ↔ y.val = f k

/-- A formula giving the output of a binary set operation on two inputs. -/
structure OperationFormula (W : Set ZFSet.{u}) (op : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) where
  formula : ∀ {α : Type}, α → α → α → Fml α
  realize : ∀ {α : Type} (ρ : α → W) (y a b : α), (formula y a b).Realize ρ ↔ (ρ y).val = op (ρ a).val (ρ b).val
  closed : ∀ {a b : ZFSet.{u}}, a ∈ W → b ∈ W → op a b ∈ W

private def bind2 {P Q : Type} (op : ∀ {α : Type}, α → α → α → Fml α)
    (f : Fml (Unit ⊕ (Unit ⊕ P))) (g : Fml (Unit ⊕ (Unit ⊕ Q))) :
    Fml (Unit ⊕ (Unit ⊕ (P ⊕ Q))) :=
  exSets fun i a => exSets fun j b =>
    f.relabel (Sum.elim (fun _ => j (i (Sum.inl ()))) (Sum.elim (fun _ => j a)
        (fun p => j (i (Sum.inr (Sum.inr (Sum.inl p))))))) ⊓
    g.relabel (Sum.elim (fun _ => j (i (Sum.inl ()))) (Sum.elim (fun _ => b)
        (fun q => j (i (Sum.inr (Sum.inr (Sum.inr q))))))) ⊓ op (j (i (Sum.inr (Sum.inl ())))) (j a) b

theorem TermFormula.binary {x : K → W} {f g : K → ZFSet.{u}} (hf : TermFormula x f) (hg : TermFormula x g)
    {op : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} (o : OperationFormula W op) :
    TermFormula x (fun k => op (f k) (g k)) := by
  obtain ⟨hfv,P,ρ,φ,hφ⟩ := hf
  obtain ⟨hgv,Q,σ,ψ,hψ⟩ := hg
  refine ⟨fun k => o.closed (hfv k) (hgv k),P ⊕ Q,Sum.elim ρ σ,bind2 o.formula φ ψ,fun k y => ?_⟩
  simp only [bind2,realize_exSets,Language.Formula.realize_inf,Language.Formula.realize_relabel,o.realize]
  let env := Sum.elim (fun _ : Unit => x k) (Sum.elim (fun _ : Unit => y) (Sum.elim ρ σ))
  have fenv (a b : W) : (extend (extend env a) b) ∘
      Sum.elim (fun _ : Unit => Sum.inl (Sum.inl (Sum.inl ())))
      (Sum.elim (fun _ : Unit => Sum.inl (Sum.inr ()))
        (fun p : P => Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl p)))))) =
      Sum.elim (fun _ => x k) (Sum.elim (fun _ => a) ρ) := by funext i; rcases i with _ | (_ | p) <;> rfl
  have genv (a b : W) : (extend (extend env a) b) ∘
      Sum.elim (fun _ : Unit => Sum.inl (Sum.inl (Sum.inl ())))
      (Sum.elim (fun _ : Unit => Sum.inr ())
        (fun p : Q => Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr p)))))) =
      Sum.elim (fun _ => x k) (Sum.elim (fun _ => b) σ) := by funext i; rcases i with _ | (_ | q) <;> rfl
  constructor
  · rintro ⟨a,b,⟨ha,hb⟩,he⟩
    exact (he.trans (congrArg₂ op ((hφ k a).1 ((fenv a b) ▸ ha)) ((hψ k b).1 ((genv a b) ▸ hb))))
  · intro he
    let a : W := ⟨f k,hfv k⟩
    let b : W := ⟨g k,hgv k⟩
    exact ⟨a,b,⟨(fenv a b).symm ▸ (hφ k a).2 rfl,(genv a b).symm ▸ (hψ k b).2 rfl⟩,he⟩

theorem TermFormula.input (x : K → W) : TermFormula x (fun k => (x k).val) :=
  ⟨fun k => (x k).prop,Empty,Empty.elim, isEq (Sum.inr (Sum.inl ())) (Sum.inl ()),
    fun _ _ => realize_isEq _ _ _⟩

theorem TermFormula.constant (x : K → W) (c : W) : TermFormula x (fun _ => c.val) :=
  ⟨fun _ => c.prop,Unit,fun _ => c,isEq (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr ())),fun _ _ => realize_isEq _ _ _⟩

end
end Forcing.SetFormula
