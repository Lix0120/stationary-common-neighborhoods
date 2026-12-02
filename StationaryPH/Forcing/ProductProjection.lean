import StationaryPH.Forcing.ProductGeneric
import StationaryPH.Forcing.ProductNames

namespace Forcing
open Set FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {P Q R : Type u} [Preorder P] [Preorder Q] [Preorder R]

/-- A product in M with its first generic coordinate. -/
structure PartialProduct (M : Set ZFSet.{u}) (P Q R : Type u) [Preorder P] [Preorder Q] [Preorder R] where
  model : ZFCMinus M
  w : P → ZFSet.{u}
  v : Q → ZFSet.{u}
  r : R → ZFSet.{u}
  hw : Function.Injective w
  hv : Function.Injective v
  hr : Function.Injective r
  pP : PosetIn M w
  pQ : PosetIn M v
  pR : PosetIn M r
  π : R ≃o P × Q
  iso_mem : graph r (prodCode w v ∘ π) ∈ M
  G : Set P
  generic : GenericOver M w G

namespace PartialProduct
variable (A : PartialProduct M P Q R)

theorem GenericOver.meets_below {w : P → ZFSet.{u}} {G : Set P} (m : PosetIn M w) (modM : ZFCMinus M)
    (hw : Function.Injective w) (gen : GenericOver M w G) (D : Set P) (hD : subsetCode w D ∈ M)
    {p : P} (hp : p ∈ G) (hd : ∀ q ≤ p, ∃ t ≤ q, t ∈ D) : (G ∩ D).Nonempty := by
  let E := {s : P | s ∈ D ∨ ∀ t ≤ s, t ∉ D}
  have hE : subsetCode w E ∈ M := by
    let args : Fin 3 → M := ![⟨ZFSet.range w,m.carrier⟩,⟨orderCode w,m.order⟩,⟨subsetCode w D,hD⟩]
    let f : Fml (Unit ⊕ Fin 3) := isMem (.inl ()) (.inr 2) ⊔ allBelow (.inr 0) (.inr 1) (.inl ())
      (fun i t => (isMem t (i (.inr 2))).not)
    apply m.subset_mem_of_formula modM f args E
    intro s
    let ρ : Unit ⊕ Fin 3 → M := Sum.elim (fun _ => ⟨w s,m.conditions s⟩) args
    change f.Realize ρ ↔ _
    rw [show f = _ from rfl,Language.Formula.realize_sup,realize_isMem,realize_allBelow hw modM m ρ _ _ _ s rfl rfl rfl]
    simp only [Language.Formula.realize_not,realize_isMem]
    exact or_congr (val_mem_subsetCode hw) (forall_congr' fun t => forall_congr' fun _ => not_congr (val_mem_subsetCode hw))
  have dense (s : P) : ∃ t ≤ s, t ∈ E := by
    by_cases h : ∃ t ≤ s, t ∈ D
    · obtain ⟨t,ht,ht'⟩ := h; exact ⟨t,ht,Or.inl ht'⟩
    · exact ⟨s,le_rfl,Or.inr fun t ht ht' => h ⟨t,ht,ht'⟩⟩
  obtain ⟨s,hs,hs'⟩ := gen.meets E hE dense
  rcases hs' with h | h
  · exact ⟨s,hs,h⟩
  · obtain ⟨u,_,hus,hup⟩ := gen.dir _ hs _ hp
    obtain ⟨t,ht,ht'⟩ := hd _ hup
    exact (h t (ht.trans hus) ht').elim

theorem below_mem {D : Set R} (hd : subsetCode A.r D ∈ M) (b : R) :
    subsetCode A.r {s | s ∈ D ∧ s ≤ b} ∈ M := by
  let a (s : D) := A.r s.1
  let t (s : D) := ZFSet.pair (A.r s.1) (A.r b)
  have h := restrict_image (a := a) (t := t) A.model.separationReplacement hd
    (.pair .input (.param (A.pR.conditions b))) .input A.pR.order
  have he := restrict_image_eq (S := D) A.r id (fun s => s ≤ b) t a (orderCode A.r)
    (fun s => pair_mem_orderCode A.hr s.1 b) (fun _ => rfl)
  simpa only [he,id_eq,exists_eq_right_right] using h

/-- Projection of a ground dense set below a fixed first-coordinate condition in G. -/
theorem project_dense {D : Set R} (hd : subsetCode A.r D ∈ M) (s : R) (hs : (A.π s).1 ∈ A.G)
    (dense : ∀ t ≤ s, ∃ z ≤ t, z ∈ D) (q : Q) (hq : q ≤ (A.π s).2) :
    ∃ t ≤ s, t ∈ D ∧ (A.π t).1 ∈ A.G ∧ (A.π t).2 ≤ q := by
  let E := {t | t ∈ D ∧ t ≤ s}
  have hE := A.below_mem hd s
  let I (z : E) := A.r z.1
  let U (z : E) := prodCode A.w A.v (A.π z.1)
  let t (z : E) := ZFSet.pair (secondCoord (U z)) (A.v q)
  let b (z : E) := firstCoord (U z)
  have iso : Term M I U := by
    have h := Term.app (.param A.iso_mem) (Term.input (v := I) (W := M))
    have ev (z : E) : valueAt (graph A.r (prodCode A.w A.v ∘ A.π)) (I z) = U z :=
      valueAt_graph A.hr z.1
    simpa only [ev] using h
  let Z := {p : P | ∃ z ∈ E, (A.π z).2 ≤ q ∧ (A.π z).1 = p}
  have hZ : subsetCode A.w Z ∈ M := by
    have he := restrict_image_eq (S := E) A.w (fun z => (A.π z).1) (fun z => (A.π z).2 ≤ q)
      t b (orderCode A.v) (fun z => by
        change ZFSet.pair (secondCoord (ZFSet.pair _ _)) _ ∈ _ ↔ _
        rw [secondCoord_pair]; exact pair_mem_orderCode A.hv _ _) (fun z => firstCoord_pair _ _)
    exact he ▸ restrict_image (a := I) A.model.separationReplacement hE (.pair iso.second (.param (A.pQ.conditions q))) iso.first A.pQ.order
  obtain ⟨_,hp,z,⟨hz,hzs⟩,hzq,rfl⟩ := GenericOver.meets_below A.pP A.model A.hw A.generic Z hZ hs (fun p hp => by
    have hs' : A.π.symm (p,q) ≤ s := A.π.le_iff_le.1 (by simpa using And.intro hp hq)
    obtain ⟨z,hz,hz'⟩ := dense _ hs'
    have h' : A.π z ≤ (p,q) := by simpa using A.π.monotone hz
    exact ⟨_,h'.1,z,⟨hz',hz.trans hs'⟩,h'.2,rfl⟩)
  exact ⟨z,hzs,hz,hp,hzq⟩

end PartialProduct
end
end Forcing
