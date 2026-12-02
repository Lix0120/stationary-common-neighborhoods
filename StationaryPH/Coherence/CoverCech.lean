import StationaryPH.Coherence.Covers
import StationaryPH.Coherence.Chains
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Coherence.CoverCech
open Set Chains OrdinalCovers FreeAbelianGroup
universe u v w w'
noncomputable section
variable {X : Type u} [TopologicalSpace X] {I : Type w} {J : Type w'} {A : Type v} [AddCommGroup A] {n : ℕ}
variable (U : Cover X I)

def intersection (s : Raw I n) : Set X := {x | ∀ j, x ∈ U.obj (s j)}

theorem isOpen_intersection (s : Raw I n) : IsOpen (intersection U s) := by
  change IsOpen {x | ∀ j, x ∈ U.obj (s j)}
  rw [show {x | ∀ j, x ∈ U.obj (s j)} = ⋂ j, U.obj (s j) from Set.ext (fun _ => Set.mem_iInter.symm)]
  exact isOpen_iInter_of_finite (fun j => U.isOpen (s j))

/-- Unordered Čech cochains of the sheaf of locally constant A-valued functions. -/
abbrev Cochains (A : Type v) (m : ℕ) := ∀ s : Raw I m, LocallyConstant (intersection U s) A

variable {U}

def differential (φ : Cochains U A n) : Cochains U A (n+1) := fun s =>
  ∑ j : Fin (n+1), (-1 : ℤ)^j.val • (φ (erase s j)).comap
    ⟨fun x => ⟨x.1,fun k => x.2 (j.succAbove k)⟩,continuous_subtype_val.subtype_mk _⟩

theorem differential_apply (φ : Cochains U A n) (s : Raw I (n+1)) (x : intersection U s) :
    differential φ s x = ∑ j : Fin (n+1), (-1 : ℤ)^j.val • φ (erase s j) ⟨x.1,fun k => x.2 (j.succAbove k)⟩ := by
  let e : LocallyConstant (intersection U s) A →+ A := (Pi.evalAddMonoidHom _ x).comp LocallyConstant.coeFnAddMonoidHom
  change e (∑ _, _) = _
  rw [map_sum]; simp only [map_zsmul]; rfl

theorem differential_differential (φ : Cochains U A n) : differential (differential φ) = 0 := by
  funext s; ext x
  simp only [differential_apply]
  apply sum_sum_faces
  intro i j hij
  have he : erase (erase s i.castSucc) j = erase (erase s j.succ) i := by
    funext k
    exact congrArg s (DFunLike.congr_fun (face_face (OrderEmbedding.ofStrictMono (id : Fin (n+2) → _) strictMono_id) hij) k)
  have eq_val (a b : Raw I n) (e : a = b) (ha : x.1 ∈ intersection U a) (hb : x.1 ∈ intersection U b) :
      φ a ⟨x.1,ha⟩ = φ b ⟨x.1,hb⟩ := by subst b; rfl
  exact eq_val _ _ he _ _

structure Refines (W : Cover X J) (U : Cover X I) where
  ind : J → I
  sub : ∀ j, W.obj j ⊆ U.obj (ind j)

variable {W : Cover X J}

def pull (r : Refines W U) (φ : Cochains U A n) : Cochains W A n := fun s =>
  (φ (r.ind ∘ s)).comap ⟨fun x => ⟨x.1,fun j => r.sub (s j) (x.2 j)⟩,continuous_subtype_val.subtype_mk _⟩

theorem differential_pull (r : Refines W U) (φ : Cochains U A n) : differential (pull r φ) = pull r (differential φ) := by
  funext s; ext x
  rw [differential_apply]
  exact (differential_apply φ (r.ind ∘ s) ⟨x.1,fun j => r.sub (s j) (x.2 j)⟩).symm

/-- An index set, an open cover, and a Čech cocycle. -/
structure Cycle (X : Type u) [TopologicalSpace X] (A : Type v) [AddCommGroup A] (m : ℕ) where
  index : Type w
  cover : Cover X index
  val : Cochains cover A (m+1)
  closed : differential val = 0

variable {m : ℕ}

def Cycle.pull (z : Cycle.{u,v,w} X A m) {J : Type w} (W : Cover X J) (r : Refines W z.cover) : Cycle.{u,v,w} X A m :=
  ⟨J,W,Coherence.CoverCech.pull r z.val,by rw [differential_pull,z.closed]; funext s; ext; rfl⟩

/-- The relations for addition, coboundaries and refinement in the Čech direct limit. -/
inductive Relation (X : Type u) [TopologicalSpace X] (A : Type v) [AddCommGroup A] :
    (d : ℕ) → FreeAbelianGroup (Cycle.{u,v,w} X A d) → Prop
  | add {d : ℕ} {I : Type w} (U : Cover X I) (a b : Cochains U A (d+1))
      (ha : differential a = 0) (hb : differential b = 0) (hs : differential (a+b) = 0) :
      Relation X A d (of ⟨I,U,a+b,hs⟩ - of ⟨I,U,a,ha⟩ - of ⟨I,U,b,hb⟩)
  | exact {m : ℕ} (z : Cycle.{u,v,w} X A (m+1)) (ψ : Cochains z.cover A (m+1)) (h : differential ψ = z.val) :
      Relation X A (m+1) (of z)
  | refine {d : ℕ} {J : Type w} (z : Cycle.{u,v,w} X A d) (W : Cover X J) (r : Refines W z.cover) :
      Relation X A d (of z - of (z.pull W r))

/-- Čech cohomology with locally constant coefficients, presented as the direct limit over open covers. -/
abbrev cohomology (X : Type u) [TopologicalSpace X] (A : Type v) [AddCommGroup A] (m : ℕ) :=
  FreeAbelianGroup (Cycle.{u,v,w} X A m) ⧸ AddSubgroup.closure {g | Relation.{u,v,w} X A m g}

def classOf (z : Cycle.{u,v,w} X A m) : cohomology.{u,v,w} X A m :=
  QuotientAddGroup.mk (of z)

theorem differential_add (a b : Cochains U A m) :
    differential (a + b) = differential a + differential b := by
  funext s; ext x
  simp only [differential_apply,Pi.add_apply,LocallyConstant.add_apply,smul_add,Finset.sum_add_distrib]

/-- The universal property of the direct limit. Compatible additive maps on the cocycles
of the open covers that annihilate coboundaries give a unique homomorphism on Čech cohomology. -/
theorem existsUnique_desc {B : Type*} [AddCommGroup B] (f : Cycle.{u,v,w} X A (m+1) → B)
    (hadd : ∀ {J : Type w} (V : Cover X J) (a b : Cochains V A (m+2))
      (ha : differential a = 0) (hb : differential b = 0),
      f ⟨J,V,a+b,by rw [differential_add,ha,hb,add_zero]⟩ = f ⟨J,V,a,ha⟩ + f ⟨J,V,b,hb⟩)
    (hexact : ∀ z (ψ : Cochains z.cover A (m+1)), differential ψ = z.val → f z = 0)
    (href : ∀ z {J : Type w} (V : Cover X J) (r : Refines V z.cover), f z = f (z.pull V r)) :
    ∃! h : cohomology.{u,v,w} X A (m+1) →+ B, ∀ z, h (classOf z) = f z := by
  let H := AddSubgroup.closure {g | Relation.{u,v,w} X A (m+1) g}
  have ker : H ≤ (FreeAbelianGroup.lift f).ker := by
    apply (AddSubgroup.closure_le _).2; intro a ha
    cases ha with
    | add V a b ha hb hs =>
      change FreeAbelianGroup.lift f _ = 0
      simp only [map_sub,lift.of,hadd V a b ha hb,add_sub_cancel_left,sub_self]
    | exact z ψ h => exact (lift.of _ _).trans (hexact z ψ h)
    | refine z V r =>
      change FreeAbelianGroup.lift f _ = 0
      simp only [map_sub,lift.of,href z V r,sub_self]
  let h := QuotientAddGroup.lift H (lift f) ker
  have ok (z) : h (classOf z) = f z := lift.of _ _
  refine ⟨h,ok,fun k hk => ?_⟩
  have eq : k.comp (QuotientAddGroup.mk' H) = h.comp (QuotientAddGroup.mk' H) := by
    apply FreeAbelianGroup.lift.ext; intro z; exact (hk z).trans (ok z).symm
  apply DFunLike.ext; intro a
  obtain ⟨g,rfl⟩ := QuotientAddGroup.mk'_surjective H a
  exact DFunLike.congr_fun eq g

/-- If every cocycle becomes a coboundary on a refinement, its Čech cohomology group vanishes. -/
theorem subsingleton_of_refinement (h : ∀ z : Cycle.{u,v,w} X A (m+1),
    ∃ (J : Type w) (W : Cover X J) (r : Refines W z.cover) (ψ : Cochains W A (m+1)),
      differential ψ = pull r z.val) : Subsingleton (cohomology.{u,v,w} X A (m+1)) := by
  let H := AddSubgroup.closure {g | Relation.{u,v,w} X A (m+1) g}
  have hg (z : Cycle.{u,v,w} X A (m+1)) : of z ∈ H := by
    obtain ⟨J,W,r,ψ,e⟩ := h z
    have h₁ : of z - of (z.pull W r) ∈ H := AddSubgroup.subset_closure (Relation.refine z W r)
    have h₂ : of (z.pull W r) ∈ H := AddSubgroup.subset_closure (Relation.exact (z.pull W r) ψ e)
    simpa only [sub_add_cancel] using H.add_mem h₁ h₂
  have ht : H = ⊤ := by
    apply top_unique; intro g hg_top
    clear hg_top
    induction g using FreeAbelianGroup.induction_on with
    | C0 => exact H.zero_mem
    | C1 z => exact hg z
    | Cn z h => exact H.neg_mem h
    | Cp a b ha hb => exact H.add_mem ha hb
  change Subsingleton (_ ⧸ H)
  rw [ht]
  exact QuotientAddGroup.subsingleton_quotient_top

end
end Coherence.CoverCech
