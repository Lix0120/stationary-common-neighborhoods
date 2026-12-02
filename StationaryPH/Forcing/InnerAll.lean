import StationaryPH.Forcing.InnerImp

namespace Forcing.ForcedEmbedding
open Set FirstOrder Cardinal SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {P Q : Type u} [Preorder P] [Preorder Q] [OrderTop Q] {W : Set ZFSet.{u}} {κ : Cardinal.{u}} {H : Name Q}
variable {w : P → ZFSet.{u}} {α : Type} [Finite α] {n : ℕ}
variable {j : ForcedEmbedding W κ Q ⊤} {m : PosetIn W w}

private abbrev more {α : Type} {n : ℕ} {T : Type*} (a : α → T) (b : Fin n → T) (z : T) : (α ⊕ Fin n) ⊕ Unit → T :=
  Sum.elim (Sum.elim a b) (fun _ => z)

private abbrev IF (φ : setLanguage.BoundedFormula α n) : InnerAssertion ((α ⊕ Fin n) ⊕ Unit) :=
  ⟨α,n,φ,Sum.inl ∘ Sum.inl,Sum.inl ∘ Sum.inr⟩

private abbrev IF₁ (φ : setLanguage.BoundedFormula α (n+1)) : InnerAssertion ((α ⊕ Fin n) ⊕ Unit) :=
  ⟨α,n+1,φ,Sum.inl ∘ Sum.inl,Fin.snoc (Sum.inl ∘ Sum.inr) (.inr ())⟩

omit [Finite α] in
private theorem snoc_more {T : Type*} (a : α → T) (b : Fin n → T) (z : T) :
    more a b z ∘ Fin.snoc (Sum.inl ∘ Sum.inr) (.inr ()) = Fin.snoc b z := by rw [Fin.comp_snoc]; rfl

theorem GenericName.locallyInner_all (g : j.GenericName (j.innerCarrier m) H) (hw : Function.Injective w)
    (ord : ∀ p q, w q ⊆ w p ↔ p ≤ q) (φ : setLanguage.BoundedFormula α (n+1))
    (a : α → j.T) (b : Fin n → j.T) (s : Q)
    (valid : ∀ i, j.InnerName (j.innerCarrier m) (Sum.elim a b i) s) :
    j.locallyInner m H (.all φ) a b s ↔ ∀ r ≤ s, ∀ z : j.T, j.InnerName (j.innerCarrier m) z r →
      j.locallyInner m H φ a (Fin.snoc b z) r := by
  constructor
  · intro h r hr z hz
    have src (f : (α ⊕ Fin n) ⊕ Unit → internalNames W w) (p : P) (hf : (IF (.all φ)).Realized f p) :
        (IF₁ φ).Realized f p := by
      change Forces _ φ _ (f ∘ Fin.snoc (Sum.inl ∘ Sum.inr) (.inr ())) p
      rw [Fin.comp_snoc]; exact hf (f (.inr ()))
    have vv : ∀ i, j.InnerName (j.innerCarrier m) (more a b z i) r :=
      fun i => by rcases i with k|u; exact forces_mono _ _ _ _ hr (valid k); exact hz
    have h' := g.rule_one hw ord (IF (.all φ)) (IF₁ φ) src vv (locallyInner_mono _ hr h)
    change j.locallyInner m H φ a (more a b z ∘ Fin.snoc (Sum.inl ∘ Sum.inr) (.inr ())) r at h'
    rwa [snoc_more] at h'
  · intro Hall p hp
    let ι := α ⊕ Fin n
    let V := Unit ⊕ (Fin 2 ⊕ ι)
    let l : ι → V := Sum.inr ∘ Sum.inr
    let d : V := .inr (.inl 0)
    let o : V := .inr (.inl 1)
    let c : V := .inl ()
    let E := (InnerAssertion.full (.all φ)).expression l d o c
    let nm := isName (0 : Fin 2) 1
    let B : Body V := fun i z => nm.relabel ![z,i d] ⊓ forcingAt φ.not (i ∘ l ∘ Sum.inl) (Fin.snoc (i ∘ l ∘ Sum.inr) z) (i d) (i o) (i c)
    let F := E ⊔ exSets B
    have ground (f : ι → internalNames W w) (p : P) : ∃ t ≤ p, F.Realize (Sum.elim (fun _ => (⟨w t,m.conditions t⟩ : W)) (denseSource m f)) := by
      obtain ⟨t,ht,yes | ⟨z,neg⟩⟩ := allDeciders_dense φ (f ∘ Sum.inl) (f ∘ Sum.inr) p
      · let ρ := Sum.elim (fun _ : Unit => (⟨w t,m.conditions t⟩ : W)) (denseSource m f)
        exact ⟨t,ht,Language.Formula.realize_sup.2 (Or.inl (((InnerAssertion.full (.all φ)).realize_expression m j.source hw l d o c ρ rfl rfl t rfl f (fun _ => rfl)).2 yes))⟩
      · let ρ := Sum.elim (fun _ : Unit => (⟨w t,m.conditions t⟩ : W)) (denseSource m f)
        let Z : W := ⟨z.1.code w,z.2⟩
        let η := extend ρ Z
        refine ⟨t,ht,Language.Formula.realize_sup.2 (Or.inr ((realize_exSets ρ B).2 ⟨Z,Language.Formula.realize_inf.2 ⟨?_,?_⟩⟩))⟩
        · rw [Language.Formula.realize_relabel]
          exact (realize_isName j.source m _ 0 1 rfl).2 ⟨z,rfl⟩
        · apply (realize_forcingAt m hw j.source φ.not _ _ (.inl d) (.inl o) (.inl c) η rfl rfl
            (f ∘ Sum.inl) (Fin.snoc (f ∘ Sum.inr) z) t (fun _ => rfl) _ rfl).2 neg
          intro i
          exact Fin.lastCases (by simp [η,Z,extend]) (fun k => by simp [η,extend]; rfl) i
    let f := Sum.elim a b
    obtain ⟨t,ht,x,hx,Hx⟩ := g.meets_of_dense ord F ground f s valid p hp
    let ρ := Sum.elim (fun _ : Unit => x) (j.denseTarget m f)
    obtain ⟨u,hu,yes | no⟩ := (holds_sup_dense E (exSets B) ρ t).1 Hx t le_rfl
    · exact ⟨u,hu.trans ht,x,Name.forcesMem_mono hu hx,((InnerAssertion.full _).holds_expression j m l d o c ρ rfl rfl u).1 yes⟩
    · obtain ⟨v,hv,z,h⟩ := (holds_exSets B ρ u).1 no u le_rfl
      let η := addArg ρ z
      obtain ⟨hn,hh⟩ := (holds_inf _ _ η v).1 h
      have env : η ∘ ![Sum.inr (),Sum.inl d] = ![z,j.innerCarrier m] := by funext i; fin_cases i <;> rfl
      have vz : j.InnerName (j.innerCarrier m) z v := by
        change Holds j.T nm ![z,j.innerCarrier m] v
        rw [← env]
        exact (holds_relabel nm _ η v).1 hn
      have inner := (holds_forcingAt j m φ.not _ _ (.inl d) (.inl o) (.inl c) η rfl rfl v).1 hh
      have ev : η ∘ Fin.snoc (Sum.inl ∘ l ∘ Sum.inr) (.inr ()) = Fin.snoc b z := by rw [Fin.comp_snoc]; rfl
      change j.innerForces m φ.not a _ x v at inner
      rw [ev] at inner
      have neg : j.locallyInner m H φ.not a (Fin.snoc b z) v := fun r hr =>
        ⟨r,le_rfl,x,Name.forcesMem_mono (hr.trans (hv.trans hu)) hx,forces_mono _ _ _ _ hr inner⟩
      have vs := hv.trans (hu.trans (ht.trans hp))
      have valid' : ∀ i, j.InnerName (j.innerCarrier m) (Sum.elim a (Fin.snoc b z) i) v := by
        rintro (i|i)
        · exact forces_mono _ _ _ _ vs (valid (.inl i))
        · exact Fin.lastCases (by simpa using vz) (fun k => by simpa using forces_mono _ _ _ _ vs (valid (.inr k))) i
      exact (local_contradiction g hw ord φ a (Fin.snoc b z) v valid' (Hall v vs z vz) neg).elim

end
end Forcing.ForcedEmbedding
