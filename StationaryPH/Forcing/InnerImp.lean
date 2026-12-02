import StationaryPH.Forcing.InnerLocalRules

namespace Forcing.ForcedEmbedding
open Set FirstOrder Cardinal SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {P Q : Type u} [Preorder P] [Preorder Q] [OrderTop Q] {W : Set ZFSet.{u}} {κ : Cardinal.{u}} {H : Name Q}
variable {w : P → ZFSet.{u}} {ι α : Type} {n : ℕ}
variable {j : ForcedEmbedding W κ Q ⊤} {m : PosetIn W w}

abbrev InnerAssertion.full (φ : setLanguage.BoundedFormula α n) : InnerAssertion (α ⊕ Fin n) :=
  ⟨α,n,φ,Sum.inl,Sum.inr⟩

theorem GenericName.rule_one [Finite ι] (g : j.GenericName (j.innerCarrier m) H) (hw : Function.Injective w)
    (ord : ∀ p q, w q ⊆ w p ↔ p ≤ q) (A B : InnerAssertion ι)
    (source : ∀ (a : ι → internalNames W w) (p : P), A.Realized a p → B.Realized a p)
    {a : ι → j.T} {s : Q} (valid : ∀ i, j.InnerName (j.innerCarrier m) (a i) s)
    (h : A.Local j m H a s) : B.Local j m H a s :=
  g.local_rule hw ord (fun _ : Unit => A) B (fun a p f => source a p (f ())) valid (fun _ => h)

theorem GenericName.rule_two [Finite ι] (g : j.GenericName (j.innerCarrier m) H) (hw : Function.Injective w)
    (ord : ∀ p q, w q ⊆ w p ↔ p ≤ q) (A B C : InnerAssertion ι)
    (source : ∀ (a : ι → internalNames W w) (p : P), A.Realized a p → B.Realized a p → C.Realized a p)
    {a : ι → j.T} {s : Q} (valid : ∀ i, j.InnerName (j.innerCarrier m) (a i) s)
    (hA : A.Local j m H a s) (hB : B.Local j m H a s) : C.Local j m H a s :=
  g.local_rule hw ord (Bool.rec A B) C (fun a p f => source a p (f false) (f true)) valid (Bool.rec hA hB)

theorem locallyInner_mono (φ : setLanguage.BoundedFormula α n) {a : α → j.T} {b : Fin n → j.T} {s t : Q}
    (le : t ≤ s) (h : j.locallyInner m H φ a b s) : j.locallyInner m H φ a b t := fun r hr => h r (hr.trans le)

theorem not_locallyInner_falsum (a : α → j.T) (b : Fin n → j.T) (q : Q) :
    ¬ j.locallyInner m H (.falsum : setLanguage.BoundedFormula α n) a b q := by
  intro h
  obtain ⟨_,_,_,_,bad⟩ := h q le_rfl
  exact bad

theorem local_contradiction [Finite α] (g : j.GenericName (j.innerCarrier m) H) (hw : Function.Injective w)
    (ord : ∀ p q, w q ⊆ w p ↔ p ≤ q) (φ : setLanguage.BoundedFormula α n)
    (a : α → j.T) (b : Fin n → j.T) (s : Q)
    (valid : ∀ i, j.InnerName (j.innerCarrier m) (Sum.elim a b i) s)
    (h : j.locallyInner m H φ a b s) (hn : j.locallyInner m H φ.not a b s) : False := by
  exact not_locallyInner_falsum a b s (g.rule_two hw ord (.full φ) (.full φ.not) (.full .falsum)
    (fun _ p hp no => no p le_rfl hp) valid h hn)

theorem GenericName.locallyInner_imp [Finite α] (g : j.GenericName (j.innerCarrier m) H) (hw : Function.Injective w)
    (ord : ∀ p q, w q ⊆ w p ↔ p ≤ q) (φ ψ : setLanguage.BoundedFormula α n)
    (a : α → j.T) (b : Fin n → j.T) (s : Q)
    (valid : ∀ i, j.InnerName (j.innerCarrier m) (Sum.elim a b i) s) :
    j.locallyInner m H (.imp φ ψ) a b s ↔ ∀ r ≤ s, j.locallyInner m H φ a b r → j.locallyInner m H ψ a b r := by
  constructor
  · intro h r hr hφ
    exact g.rule_two hw ord (.full (.imp φ ψ)) (.full φ) (.full ψ) (fun _ p hi hl => hi p le_rfl hl)
      (fun i => forces_mono _ _ _ _ hr (valid i)) (locallyInner_mono _ hr h) hφ
  · intro Himp p hp
    let ι := α ⊕ Fin n
    let V := Unit ⊕ (Fin 2 ⊕ ι)
    let l : ι → V := Sum.inr ∘ Sum.inr
    let d : V := .inr (.inl 0)
    let o : V := .inr (.inl 1)
    let c : V := .inl ()
    let E (χ : setLanguage.BoundedFormula α n) := (InnerAssertion.full χ).expression l d o c
    let F := E (.imp φ ψ) ⊔ (E φ ⊓ E ψ.not)
    have ground (f : ι → internalNames W w) (p : P) : ∃ t ≤ p, F.Realize (Sum.elim (fun _ => (⟨w t,m.conditions t⟩ : W)) (denseSource m f)) := by
      obtain ⟨t,ht,h⟩ := impDeciders_dense φ ψ (f ∘ Sum.inl) (f ∘ Sum.inr) p
      let ρ := Sum.elim (fun _ : Unit => (⟨w t,m.conditions t⟩ : W)) (denseSource m f)
      have ev (χ : setLanguage.BoundedFormula α n) := (InnerAssertion.full χ).realize_expression m j.source hw l d o c ρ rfl rfl t rfl f (fun _ => rfl)
      exact ⟨t,ht,Language.Formula.realize_sup.2 (h.imp (ev _).2 (fun h => Language.Formula.realize_inf.2 ⟨(ev _).2 h.1,(ev _).2 h.2⟩))⟩
    let f := Sum.elim a b
    obtain ⟨t,ht,x,hx,Hx⟩ := g.meets_of_dense ord F ground f s valid p hp
    let ρ := Sum.elim (fun _ : Unit => x) (j.denseTarget m f)
    obtain ⟨u,hu,h | h⟩ := (holds_sup_dense _ _ ρ t).1 Hx t le_rfl
    · exact ⟨u,hu.trans ht,x,Name.forcesMem_mono hu hx,((InnerAssertion.full _).holds_expression j m l d o c ρ rfl rfl u).1 h⟩
    · obtain ⟨hl,hn⟩ := (holds_inf _ _ ρ u).1 h
      have loc (χ : setLanguage.BoundedFormula α n) (hχ : Holds j.T (E χ) ρ u) : j.locallyInner m H χ a b u :=
        (InnerAssertion.full χ).local_of (a := f) (Name.forcesMem_mono hu hx) (((InnerAssertion.full χ).holds_expression j m l d o c ρ rfl rfl u).1 hχ)
      have us := hu.trans (ht.trans hp)
      exact (local_contradiction g hw ord ψ a b u (fun i => forces_mono _ _ _ _ us (valid i)) (Himp u us (loc _ hl)) (loc _ hn)).elim

end
end Forcing.ForcedEmbedding
