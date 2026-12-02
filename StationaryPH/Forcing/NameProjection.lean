import StationaryPH.Iteration.NamedCoordinates
import StationaryPH.Forcing.NamedExtension

namespace Forcing
open Set FirstOrder SetFormula
universe u
noncomputable section
variable {S P : Type u} [Preorder S] [Preorder P]

/-- A forcing projection with the lifting condition stated up to strengthening. -/
structure ForcingProjection (S P : Type u) [Preorder S] [Preorder P] where
  map : S → P
  mono : Monotone map
  lift : ∀ s : S, ∀ p ≤ map s, ∃ t ≤ s, map t ≤ p

namespace ForcingProjection
variable (π : ForcingProjection S P)

private abbrev w (_ : P) : ZFSet.{u} := ∅

private def filter : GenericFilterName (univ : Set ZFSet.{u}) (w (P := P)) S :=
  .projection _ _ π.map π.mono π.lift

def name (τ : Name P) := π.filter.eval τ

private theorem locally_iff (F : P → Prop) (down : ∀ {p q}, q ≤ p → F p → F q)
    (regular : ∀ p, (∀ q ≤ p, ∃ r ≤ q, F r) → F p) (s : S) :
    π.filter.locally F s ↔ F (π.map s) := by
  constructor
  · intro h
    apply regular
    intro p hp
    obtain ⟨t,ht,hπ⟩ := π.lift s p hp
    obtain ⟨u,hu,r,hm,hr⟩ := h t ht
    exact ⟨π.map u,(π.mono hu).trans hπ,down hm hr⟩
  · exact fun h => π.filter.locally_of (show π.filter.mem s (π.map s) from le_rfl) h

private theorem definable : AtomicDefinability (univ : Set ZFSet.{u}) (w (P := P)) :=
  ⟨fun _ _ _ _ => trivial,fun _ _ _ _ => trivial⟩

theorem eq_iff (a b : Name P) (s : S) : (π.name a).ForcesEq (π.name b) s ↔ a.ForcesEq b (π.map s) :=
  (π.filter.eq_iff definable (fun _ _ => trivial) (x := a) (y := b) trivial trivial s).trans
    (π.locally_iff _ Name.forcesEq_mono (fun _ => Name.forcesEq_of_dense) s)

theorem mem_iff (a b : Name P) (s : S) : (π.name a).ForcesMem (π.name b) s ↔ a.ForcesMem b (π.map s) :=
  (π.filter.mem_iff definable (fun _ _ => trivial) (x := a) (y := b) trivial trivial s).trans
    (π.locally_iff _ Name.forcesMem_mono (fun _ => Name.forcesMem_of_dense) s)

theorem check_eq [OrderTop P] [OrderTop S] (a : ZFSet.{u}) (s : S) : (π.name (check a)).ForcesEq (check a) s :=
  π.filter.eval_check ⟨fun _ => trivial,trivial,trivial⟩ a s

def family (T : Set (Name P)) := Set.range fun t : T => π.name t.1

abbrev liftName {T : Set (Name P)} (t : T) : π.family T := ⟨π.name t.1,t,rfl⟩

theorem forces_iff {T : Set (Name P)} {α : Type} {n} (φ : setLanguage.BoundedFormula α n)
    (a : α → T) (b : Fin n → T) (s : S) :
    Forces (π.family T) φ (π.liftName ∘ a) (π.liftName ∘ b) s ↔ Forces T φ a b (π.map s) := by
  have term (v : setLanguage.Term (α ⊕ Fin n)) :
      nameOf (π.liftName ∘ a) (π.liftName ∘ b) v = π.name (nameOf a b v) := by
    unfold nameOf; rcases varOf v with i|i <;> rfl
  induction φ generalizing s with
  | falsum => rfl
  | equal z w => simp only [Forces,term,π.eq_iff]
  | rel R v => cases R; simp only [Forces,term,π.mem_iff]
  | imp φ ψ ih jh =>
    constructor
    · intro H q hq hφ
      apply forces_of_dense
      intro r hr
      obtain ⟨t,ht,ht'⟩ := π.lift s r (hr.trans hq)
      exact ⟨_,ht',(jh b t term).1 (H t ht ((ih b t term).2 (forces_mono T φ _ _ (ht'.trans hr) hφ)))⟩
    · intro H t ht hφ
      exact (jh b t term).2 (H (π.map t) (π.mono ht) ((ih b t term).1 hφ))
  | @all n φ ih =>
    have H (x : T) : Forces (π.family T) φ (π.liftName ∘ a) (Fin.snoc (π.liftName ∘ b) (π.liftName x)) s ↔
        Forces T φ a (Fin.snoc b x) (π.map s) := by
      have he : Fin.snoc (π.liftName ∘ b) (π.liftName x) = π.liftName ∘ Fin.snoc b x := by
        funext i; exact Fin.lastCases (by simp) (fun k => by simp) i
      rw [he]; apply ih
      intro v; unfold nameOf; rcases varOf v with i|i <;> rfl
    constructor
    · intro h x; exact (H x).1 (h (π.liftName x))
    · intro h y
      obtain ⟨x,eq⟩ := y.2
      obtain rfl : π.liftName x = y := Subtype.ext eq
      exact (H x).2 (h x)

theorem member_locally (a : Name P) (y : Name S) {s : S} (h : y.ForcesMem (π.name a) s) (t : S) (ht : t ≤ s) :
    ∃ u ≤ t, ∃ x : Name P, x.ForcesMem a (π.map u) ∧ y.ForcesEq (π.name x) u := by
  cases a with | mk I a d =>
    obtain ⟨u,hu,⟨i,v,hv⟩,huv,he⟩ := h t ht
    exact ⟨u,hu,a i,Name.forcesMem_of_tag a d i ((π.mono huv).trans hv),he⟩

theorem transitive {D : Name P} {p : P} (tr : ∀ a b : Name P, ∀ q ≤ p, a.ForcesMem D q → b.ForcesMem a q → b.ForcesMem D q)
    {s : S} (hs : π.map s ≤ p) (a b : Name S) {q : S} (hq : q ≤ s)
    (ha : a.ForcesMem (π.name D) q) (hb : b.ForcesMem a q) : b.ForcesMem (π.name D) q := by
  apply Name.forcesMem_of_dense
  intro t ht
  obtain ⟨r,hr,x,hx,ex⟩ := π.member_locally D a ha t ht
  have h' := Name.forcesMem_congr (Name.forcesEq_refl _ _) ex (Name.forcesMem_mono (hr.trans ht) hb)
  obtain ⟨v,hv,y,hy,ey⟩ := π.member_locally x b h' r le_rfl
  have hvs := hv.trans (hr.trans (ht.trans hq))
  have hD := tr _ _ _ ((π.mono hvs).trans hs) (Name.forcesMem_mono (π.mono hv) hx) hy
  exact ⟨v,hv.trans hr,Name.forcesMem_congr (Name.forcesEq_symm ey) (Name.forcesEq_refl _ _) ((π.mem_iff y D v).2 hD)⟩

variable [OrderTop S] [OrderTop P] {W : Set ZFSet.{u}} {κ : Cardinal.{u}}

def inModel {D : Name P} (a : modelNames D (⊤ : P)) : modelNames (π.name D) (⊤ : S) :=
  ⟨π.name a.1,(π.mem_iff _ _ _).2 (Name.forcesMem_mono le_top a.2)⟩

theorem holds_model {D : Name P} (z : modelNames D (⊤ : P)) {α : Type} (φ : Fml α) (a : α → modelNames D (⊤ : P)) (s : S) :
    Holds (modelNames (π.name D) (⊤ : S)) φ (π.inModel ∘ a) s ↔ Holds (modelNames D (⊤ : P)) φ a (π.map s) := by
  let i (b : π.family (modelNames D (⊤ : P))) : modelNames (π.name D) (⊤ : S) := ⟨b.1,by
    obtain ⟨x,hx⟩ := b.2
    exact hx ▸ (π.inModel x).2⟩
  have cover (x : modelNames (π.name D) (⊤ : S)) (t : S) (ht : t ≤ ⊤) :
      ∃ r ≤ t, ∃ b, (i b).1.ForcesEq x.1 r := by
    obtain ⟨u,hu,y,hy,he⟩ := π.member_locally D x.1 x.2 t ht
    obtain ⟨y',ee⟩ := extend_local_name D ⊤ (π.map u) z y hy
    exact ⟨u,hu,π.liftName y',Name.forcesEq_trans ((π.eq_iff _ _ _).2 ee) (Name.forcesEq_symm he)⟩
  have h := forces_of_local_representatives i (fun _ => rfl) ⊤ cover φ (π.liftName ∘ a)
    (π.liftName ∘ (Fin.elim0 : Fin 0 → modelNames D (⊤ : P))) s le_top
  rw [Subsingleton.elim (i ∘ π.liftName ∘ (Fin.elim0 : Fin 0 → modelNames D (⊤ : P))) Fin.elim0] at h
  exact h.symm.trans (π.forces_iff φ a Fin.elim0 s)

/-- Pullback of a forced elementary embedding along a forcing projection. -/
def embedding (j : ForcedEmbedding W κ P ⊤) : ForcedEmbedding W κ S ⊤ where
  source := j.source
  kappa_mem := j.kappa_mem
  target := π.name j.target
  transitive _ _ _ h := π.transitive j.transitive le_top _ _ h
  image x := π.inModel (j.image x)
  elementary φ a h := (π.holds_model j.seed φ (j.image ∘ a) ⊤).2 (forces_mono _ _ _ _ le_top (j.elementary φ a h))
  fixed x h := Name.forcesEq_trans ((π.eq_iff _ _ _).2 (Name.forcesEq_mono le_top (j.fixed x h))) (π.check_eq _ _)
  moved := Name.forcesMem_congr (π.check_eq _ _) (Name.forcesEq_refl _ _) ((π.mem_iff _ _ _).2 (Name.forcesMem_mono le_top j.moved))

end ForcingProjection
end
end Forcing
