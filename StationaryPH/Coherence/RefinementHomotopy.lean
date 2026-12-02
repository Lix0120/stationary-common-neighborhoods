import StationaryPH.Coherence.Prism
import StationaryPH.Coherence.CechVanishing

namespace Coherence.CoverCech
open Set Order Filter Topology OrdinalCovers CanonicalSections Chains FreeAbelianGroup
universe u v w
noncomputable section
variable {K : Type u} [LinearOrder K] [TopologicalSpace K] [OrderTopology K]
    {A : Type v} [AddCommGroup A] {I : Type w} {U : Cover K I} {n : ℕ}

variable (F G : K → LocallyConstant K I)
    (hF : ∀ b x, x ≤ b → x ∈ U.obj (F b x)) (hG : ∀ b x, x ≤ b → x ∈ U.obj (G b x))

/-- Two systems of locally constant choices give cohomologous restrictions on compact initial intervals. -/
theorem homotopy_onInitial (φ : Cochains U A (n+2)) (closed : differential φ = 0) :
    ∃ θ : Rows K A (n+1), ∀ s : Raw K (n+2), ∀ x : K, (∀ j, x ≤ s j) →
      cob θ s x = onInitial F hF φ s x - onInitial G hG φ s x := by
  let i (b : K) : K × Bool := (b,false)
  let j (b : K) : K × Bool := (b,true)
  let f (b : K × Bool) : LocallyConstant K I := Bool.rec (F b.1) (G b.1) b.2
  have hf (b : K × Bool) (x : K) (hx : x ≤ b.1) : x ∈ U.obj (f b x) := by
    rcases b with ⟨b,_ | _⟩
    · exact hF b x hx
    · exact hG b x hx
  let Z := onProjection Prod.fst f hf φ
  let H := (lift Z).comp (prism i j (n+1))
  refine ⟨fun s => H (of s),fun s x hx => ?_⟩
  let e : LocallyConstant K A →+ A := (Pi.evalAddMonoidHom _ x).comp LocallyConstant.coeFnAddMonoidHom
  let T := e.comp (lift Z)
  have te (t : Raw (K × Bool) (n+2)) : T (of t) = Z t x := by simp [T,e]
  have H₀ : AddSubgroup.closure (of '' {t : Raw (K × Bool) (n+3) | ∀ a, x ≤ (t a).1}) ≤
      (T.comp (boundary (n+2))).ker := by
    apply (AddSubgroup.closure_le _).2; rintro _ ⟨t,ht,rfl⟩
    change T (boundary _ (of t)) = 0
    rw [boundary_of,map_sum]; simp only [map_zsmul,te]
    let z (a) := f (t a) x
    let y : intersection U z := ⟨x,fun a => hf _ _ (ht a)⟩
    have hz : differential φ z y = 0 := congrArg (fun ψ : Cochains U A (n+3) => ψ z y) closed
    rw [differential_apply] at hz
    apply Eq.trans _ hz
    apply Finset.sum_congr rfl; intro a _
    exact congrArg ((-1 : ℤ)^a.val • ·) (onProjection_apply Prod.fst f hf φ _ x (fun k => ht (a.succAbove k)))
  have hzero : T (boundary _ (prism i j _ (of s))) = 0 :=
    H₀ (prism_mem i j {p | x ≤ p.1} _ s hx hx)
  have h := congrArg T (boundary_prism i j (n+1) (of s))
  rw [map_add,map_sub,hzero,zero_add,mapVertices_of,mapVertices_of,te,te] at h
  have ev : evaluateAt x (fun t : Raw K (n+1) => H (of t)) = T.comp (prism i j (n+1)) := by
    apply lift.ext; intro a; exact lift.of _ a
  rw [← eval_boundary,ev]; exact h

variable [SuccOrder K]

omit [OrderTopology K] in
theorem jump_cob {B : Rows K A n} {C : Rows K A (n+1)} (h : ∀ s x, domain x s → cob B s x = C s x) :
    d (jumpFamily B) = jumpFamily C := by
  funext x s
  let t : Raw K (n+1) := fun j => (s j).1
  change (∑ j : Fin (n+1), (-1 : ℤ)^j.val • (B (erase t j) (succ x) - B (erase t j) x)) = C t (succ x) - C t x
  simp only [smul_sub,Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) (h t _ (fun j => succ_le_of_lt (s j).2)) (h t _ (fun j => (s j).2.le))

theorem homotopy_jump (φ : Cochains U A (n+2)) (closed : differential φ = 0) :
    ∃ θ : Rows K A (n+1), d (jumpFamily θ) = jumpFamily (onInitial F hF φ) - jumpFamily (onInitial G hG φ) := by
  obtain ⟨θ,hθ⟩ := homotopy_onInitial F G hF hG φ closed
  refine ⟨θ,(jump_cob (C := onInitial F hF φ - onInitial G hG φ) hθ).trans ?_⟩
  funext x s
  simp only [jumpFamily,Pi.sub_apply,LocallyConstant.sub_apply]
  abel

end
end Coherence.CoverCech
