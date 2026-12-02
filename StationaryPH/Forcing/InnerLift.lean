import StationaryPH.Forcing.IteratedTruth
import StationaryPH.Forcing.ExtensionChoice

namespace Forcing.ForcedEmbedding
open Set FirstOrder Cardinal SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {P Q : Type u} [Preorder P] [Preorder Q] [OrderTop Q] {W : Set ZFSet.{u}} {κ : Cardinal.{u}} {w : P → ZFSet.{u}}
variable (j : ForcedEmbedding W κ Q ⊤) (m : PosetIn W w) {G : Set P} {H : Name Q}

theorem elementary_finite {α : Type} [Finite α] (φ : Fml α) (a : α → W) (h : φ.Realize a) :
    Holds j.T φ (j.image ∘ a) ⊤ := by
  classical
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin α
  let ψ := φ.relabel e
  have truth : ψ.Realize (a ∘ e.symm) := by simpa only [ψ,Language.Formula.realize_relabel,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using h
  have l := (holds_relabel φ e (j.image ∘ (a ∘ e.symm)) ⊤).1 (j.elementary ψ _ truth)
  simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using l

abbrev imageName (a : internalNames W w) : j.T := j.image ⟨a.1.code w,a.2⟩

theorem imageName_valid (a : internalNames W w) : j.Valid m (j.imageName a) ⊤ := by
  let f : Fin 2 → W := ![⟨a.1.code w,a.2⟩,⟨_,m.carrier⟩]
  have h := j.elementary (isName (0 : Fin 2) 1) f ((realize_isName j.source m f 0 1 rfl).2 ⟨a,rfl⟩)
  have e : j.image ∘ f = ![j.imageName a,j.innerCarrier m] := by funext i; fin_cases i <;> rfl
  rw [e] at h
  exact h

theorem imageName_forcing {α : Type} [Finite α] {n : ℕ} (hw : Function.Injective w)
    (φ : setLanguage.BoundedFormula α n) (a : α → internalNames W w) (b : Fin n → internalNames W w)
    (p : P) (h : Forces (internalNames W w) φ a b p) :
    j.innerForces m φ (j.imageName ∘ a) (j.imageName ∘ b) (j.image ⟨w p,m.conditions p⟩) ⊤ := by
  let ρ : (α ⊕ Fin n) ⊕ Fin 3 → W := Sum.elim (Sum.elim
    (fun i => ⟨(a i).1.code w,(a i).2⟩) (fun i => ⟨(b i).1.code w,(b i).2⟩))
    ![⟨w p,m.conditions p⟩,⟨_,m.carrier⟩,⟨_,m.order⟩]
  let φ' := forcingFormula φ (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) (Sum.inr (1 : Fin 3)) (.inr 2) (.inr 0)
  have truth : φ'.Realize ρ := (realize_forcingFormula hw j.source m φ ρ _ _ _ _ _ rfl rfl a b p (fun _ => rfl) (fun _ => rfl) rfl).2 h
  have e : j.image ∘ ρ = Sum.elim (Sum.elim (j.imageName ∘ a) (j.imageName ∘ b))
      ![j.image ⟨w p,m.conditions p⟩,j.innerCarrier m,j.innerOrder m] := by
    funext i; rcases i with (i|i)|i
    · rfl
    · rfl
    · fin_cases i <;> rfl
  have L := j.elementary_finite φ' ρ truth
  rw [e] at L
  exact L

variable (H G) in
def liftImage (x : extension W w G) : modelNames (j.innerModel (j.innerCarrier m) H) ⊤ :=
  let a := j.imageName (nameOfValue x)
  ⟨Name.valuation H a.1,j.inner_mem _ _ a le_rfl (j.imageName_valid m _)⟩

theorem imageName_truth {α : Type} [Finite α] (hw : Function.Injective w) (gen : GenericOver W w G)
    (contains : ∀ p ∈ G, (j.image ⟨w p,m.conditions p⟩).1.ForcesMem H ⊤)
    (φ : Fml α) (x : α → extension W w G) (a : α → internalNames W w)
    (val : ∀ i, (a i).1.val G = (x i).1) (h : φ.Realize x) :
    j.locallyInner m H φ (j.imageName ∘ a) Fin.elim0 ⊤ := by
  obtain ⟨p,hp,F⟩ := (m.truth_extension j.source hw gen φ x a val).1 h
  have v := j.imageName_forcing m hw φ a Fin.elim0 p F
  have e : j.imageName (w := w) ∘ (Fin.elim0 : Fin 0 → internalNames W w) = Fin.elim0 := by funext i; exact i.elim0
  rw [e] at v
  exact fun s hs => ⟨s,le_rfl,j.image ⟨_,m.conditions p⟩,Name.forcesMem_mono hs (contains p hp),forces_mono _ _ _ _ hs v⟩

theorem imageName_congr (hw : Function.Injective w) (gen : GenericOver W w G)
    (contains : ∀ p ∈ G, (j.image ⟨w p,m.conditions p⟩).1.ForcesMem H ⊤) (atoms : j.AtomicInnerTruth m H)
    {a b : internalNames W w} (eq : a.1.val G = b.1.val G) :
    (Name.valuation H (j.imageName a).1).ForcesEq (Name.valuation H (j.imageName b).1) ⊤ := by
  let f : Fin 2 → internalNames W w := ![a,b]
  let x : Fin 2 → extension W w G := fun i => ⟨(f i).1.val G,(f i).1,(f i).2,rfl⟩
  have v := j.imageName_truth m hw gen contains (isEq (0 : Fin 2) 1) x f (fun _ => rfl) ((realize_isEq x 0 1).2 eq)
  have e : j.imageName ∘ f = ![j.imageName a,j.imageName b] := by funext i; fin_cases i <;> rfl
  rw [e] at v
  exact (atoms.eq _ _ _ (j.imageName_valid m a) (j.imageName_valid m b)).2 v

theorem liftImage_rep (hw : Function.Injective w) (gen : GenericOver W w G)
    (contains : ∀ p ∈ G, (j.image ⟨w p,m.conditions p⟩).1.ForcesMem H ⊤) (atoms : j.AtomicInnerTruth m H)
    (x : extension W w G) (a : internalNames W w) (val : a.1.val G = x.1) :
    (j.liftImage m G H x).1.ForcesEq (Name.valuation H (j.imageName a).1) ⊤ :=
  j.imageName_congr m hw gen contains atoms ((val_nameOfValue x).trans val.symm)

theorem liftImage_ground [OrderTop P] (hw : Function.Injective w) (gen : GenericOver W w G)
    (contains : ∀ p ∈ G, (j.image ⟨w p,m.conditions p⟩).1.ForcesMem H ⊤) (atoms : j.AtomicInnerTruth m H)
    {M N : Set ZFSet.{u}} (M₀ : ZFCMinus M) (N₀ : Transitive N) (e : M ↪ₑ[setLanguage] N)
    (inc : M ⊆ W) (ground : ∀ z : M, (j.image ⟨z.1,inc z.2⟩).1.ForcesEq (check (e z).1) ⊤)
    (ht : w ⊤ ∈ M) (fixed_top : (e ⟨w ⊤,ht⟩).1 = w ⊤) (z : M) :
    (j.liftImage m G H ⟨z.1,ground_subset_extension j.source (m.conditions ⊤) (gen.top_mem m) (inc z.2)⟩).1.ForcesEq (check (e z).1) ⊤ := by
  have topE := ground ⟨w ⊤,ht⟩
  rw [fixed_top] at topE
  have one : (check (w ⊤)).ForcesMem H ⊤ := Name.forcesMem_congr topE (Name.forcesEq_refl _ _) (contains ⊤ (gen.top_mem m))
  let τ : internalNames W w := ⟨check z.1,inc (M₀.checkCode_mem w ht z.2)⟩
  have E := ground ⟨τ.1.code w,M₀.checkCode_mem w ht z.2⟩
  have ec := map_check M₀ N₀ e w w ht fixed_top z
  rw [ec] at E
  exact Name.forcesEq_trans (j.liftImage_rep m hw gen contains atoms ⟨z.1,ground_subset_extension j.source (m.conditions ⊤) (gen.top_mem m) (inc z.2)⟩ τ (val_check (gen.top_mem m) z.1))
    (Name.forcesEq_trans (Name.valuation_congr H E) (Name.valuation_checkCode H w _ one))

theorem liftImage_elementary (hw : Function.Injective w) (ord : ∀ p q, w q ⊆ w p ↔ p ≤ q)
    (gen : GenericOver W w G) (g : j.GenericName (j.innerCarrier m) H)
    (contains : ∀ p ∈ G, (j.image ⟨w p,m.conditions p⟩).1.ForcesMem H ⊤)
    {n : ℕ} (φ : Fml (Fin n)) (x : Fin n → extension W w G) (h : φ.Realize x) :
    ForcesIn (j.innerModel (j.innerCarrier m) H) φ (fun i => (j.liftImage m G H (x i)).1) Fin.elim0 ⊤ := by
  let a := nameOfValue ∘ x
  let b := j.imageName ∘ a
  have valid (i : Fin n ⊕ Fin 0) : j.Valid m (Sum.elim b Fin.elim0 i) ⊤ := by
    rcases i with i | i
    · exact j.imageName_valid m _
    · exact i.elim0
  have L := (g.forcing_theorem hw ord φ b Fin.elim0 ⊤ valid).2 (j.imageName_truth m hw gen contains φ x a (fun i => val_nameOfValue (x i)) h)
  have e : (fun i : Fin 0 => Name.valuation H ((Fin.elim0 i : j.T).1)) = Fin.elim0 := by funext i; exact i.elim0
  rw [e] at L
  exact L

/-- The elementary lift on the second generic extension, with the critical point of the ground embedding. -/
def liftGeneric [OrderTop P] (hw : Function.Injective w) (ord : ∀ p q, w q ⊆ w p ↔ p ≤ q)
    (gen : GenericOver W w G) (g : j.GenericName (j.innerCarrier m) H)
    (contains : ∀ p ∈ G, (j.image ⟨w p,m.conditions p⟩).1.ForcesMem H ⊤)
    {M N : Set ZFSet.{u}} (M₀ : ZFCMinus M) (N₀ : Transitive N) (e : M ↪ₑ[setLanguage] N)
    (inc : M ⊆ W) (ground : ∀ z : M, (j.image ⟨z.1,inc z.2⟩).1.ForcesEq (check (e z).1) ⊤)
    (ht : w ⊤ ∈ M) (etop : (e ⟨w ⊤,ht⟩).1 = w ⊤) (hk : kappaSet κ ∈ M)
    (fixed : ∀ i (hi : vertex κ i ∈ M), (e ⟨_,hi⟩).1 = vertex κ i)
    (moved : kappaSet κ ∈ (e ⟨_,hk⟩).1) : ForcedEmbedding (extension W w G) κ Q ⊤ := by
  let X := extension W w G
  have groundX := ground_subset_extension j.source (m.conditions ⊤) (gen.top_mem m)
  have atoms := g.atomic_inner_truth hw ord
  have agree := j.liftImage_ground m hw gen contains atoms M₀ N₀ e inc ground ht etop
  refine ofRelative (m.extension_zfc j.source hw gen) (groundX (inc hk)) (j.innerModel (j.innerCarrier m) H)
    (j.inner_transitive m H) (j.liftImage m G H) (j.liftImage_elementary m hw ord gen g contains) ?_ ?_
  · intro i _
    have hi : vertex κ i ∈ M := M₀.transitive hk (mem_subsetCode.2 ⟨i,trivial,rfl⟩)
    simpa only [fixed i hi] using agree ⟨_,hi⟩
  · exact Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_symm (agree ⟨_,hk⟩)) ((Name.forcesMem_check_iff _ _ _).2 moved)

end
end Forcing.ForcedEmbedding
