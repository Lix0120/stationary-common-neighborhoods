import StationaryPH.Coherence.RefinementHomotopy

namespace Coherence.CoverCech
open Set Order OrdinalCovers CanonicalSections Chains
universe u v w
noncomputable section
variable {K : Type u} [LinearOrder K] [OrderBot K] [WellFoundedLT K] [SuccOrder K] [NoMaxOrder K]
    [TopologicalSpace K] [OrderTopology K] {A : Type v} [AddCommGroup A] {I J : Type w} {n : ℕ}

def selector (U : Cover K I) (b : K) := Classical.choose (bounded_selection U b)

theorem selector_mem (U : Cover K I) (b x : K) (h : x ≤ b) : x ∈ U.obj (selector U b x) :=
  Classical.choose_spec (bounded_selection U b) x h

variable {U : Cover K I} (F : K → LocallyConstant K I) (hF : ∀ b x, x ≤ b → x ∈ U.obj (F b x))

def jumpCycle (φ : Cochains U A (n+2)) (hφ : differential φ = 0) : Cech.cocycles K A (n+1) :=
  ⟨⟨jumpFamily (onInitial F hF φ),jumpFamily_finite _⟩,Subtype.ext (jumpFamily_closed _ (closed_onInitial F hF φ hφ))⟩

def jumpClass (z : Cycle.{u,v,w} K A (n+1)) : Cech.cohomology K A (n+1) :=
  QuotientAddGroup.mk (jumpCycle (selector z.cover) (selector_mem z.cover) z.val z.closed)

theorem jumpClass_eq (φ : Cochains U A (n+2)) (hφ : differential φ = 0) :
    jumpClass ⟨I,U,φ,hφ⟩ = QuotientAddGroup.mk (jumpCycle F hF φ hφ) := by
  obtain ⟨θ,hh⟩ := homotopy_jump (selector U) F (selector_mem U) hF φ hφ
  apply QuotientAddGroup.eq_iff_sub_mem.2
  exact ⟨⟨jumpFamily θ,jumpFamily_finite θ⟩,Subtype.ext (Subtype.ext hh)⟩

omit [OrderBot K] [WellFoundedLT K] [NoMaxOrder K] [OrderTopology K] in
theorem jump_congr (φ ψ : Rows K A n) (h : ∀ s x, domain x s → φ s x = ψ s x) : jumpFamily φ = jumpFamily ψ := by
  funext x s
  exact congrArg₂ (· - ·) (h _ _ (fun j => succ_le_of_lt (s j).2)) (h _ _ (fun j => (s j).2.le))

theorem jumpClass_add (a b : Cochains U A (n+2)) (ha : differential a = 0) (hb : differential b = 0)
    (hs : differential (a+b) = 0) :
    jumpClass ⟨I,U,a+b,hs⟩ = jumpClass ⟨I,U,a,ha⟩ + jumpClass ⟨I,U,b,hb⟩ := by
  apply congrArg QuotientAddGroup.mk
  apply Subtype.ext; apply Subtype.ext; funext x s
  let t : Raw K (n+2) := fun j => (s j).1
  let f := selector U
  let hf := selector_mem U
  change (onInitial f hf (a+b) t (succ x) - onInitial f hf (a+b) t x) =
    (onInitial f hf a t (succ x) - onInitial f hf a t x) + (onInitial f hf b t (succ x) - onInitial f hf b t x)
  have eq (y : K) (hy : ∀ j, y ≤ t j) : onInitial f hf (a+b) t y = onInitial f hf a t y + onInitial f hf b t y := by
    rw [onInitial_apply _ _ _ _ _ hy,onInitial_apply _ _ _ _ _ hy,onInitial_apply _ _ _ _ _ hy]; rfl
  rw [eq (succ x) (fun j => succ_le_of_lt (s j).2),eq x (fun j => (s j).2.le)]
  abel

theorem jumpClass_exact (z : Cycle.{u,v,w} K A (n+1)) (ψ : Cochains z.cover A (n+1))
    (h : differential ψ = z.val) : jumpClass z = 0 := by
  let f := selector z.cover
  let hf := selector_mem z.cover
  let θ := onInitial f hf ψ
  apply (QuotientAddGroup.eq_zero_iff _).2
  refine ⟨⟨jumpFamily θ,jumpFamily_finite _⟩,Subtype.ext (Subtype.ext (jump_cob ?_))⟩
  intro s x hx
  change cob θ s x = onInitial f hf z.val s x
  rw [← h,onInitial_apply _ _ _ _ _ hx,differential_apply]
  apply Finset.sum_congr rfl; intro j _
  exact congrArg ((-1 : ℤ)^j.val • ·) (onInitial_apply f hf ψ (erase s j) _ (fun k => hx _))

theorem jumpClass_pull (z : Cycle.{u,v,w} K A (n+1)) (W : Cover K J) (r : Refines W z.cover) :
    jumpClass z = jumpClass (z.pull W r) := by
  let g := selector W
  let h := selector_mem W
  let f (b : K) := (g b).map r.ind
  have hf (b x : K) (hx : x ≤ b) : x ∈ z.cover.obj (f b x) := r.sub _ (h b x hx)
  rw [show jumpClass z = _ from jumpClass_eq f hf z.val z.closed]
  apply congrArg QuotientAddGroup.mk
  apply Subtype.ext; apply Subtype.ext; apply jump_congr; intro s x hx
  rw [onInitial_apply _ _ _ _ _ hx,onInitial_apply _ _ _ _ _ hx]
  rfl

/-- The jump homomorphism from the all-cover Čech group to the finite-support cohomology of the initial segments. -/
def jumpHom : cohomology.{u,v,w} K A (n+1) →+ Cech.cohomology K A (n+1) :=
  Classical.choose (existsUnique_desc jumpClass (fun _ a b ha hb => jumpClass_add a b ha hb _)
    jumpClass_exact (fun z _ W r => jumpClass_pull z W r)).exists

@[simp] theorem jumpHom_classOf (z : Cycle.{u,v,w} K A (n+1)) : jumpHom (classOf z) = jumpClass z :=
  Classical.choose_spec (existsUnique_desc jumpClass (fun _ a b ha hb => jumpClass_add a b ha hb _)
    jumpClass_exact (fun z _ W r => jumpClass_pull z W r)).exists z

end
end Coherence.CoverCech
