import StationaryPH.Coherence.Chains
import Mathlib.Algebra.Group.Subgroup.Finite

namespace Coherence.Chains
open Set FreeAbelianGroup
universe u v
noncomputable section
variable {K : Type u} {L : Type v} {n : ℕ}

def mapVertices (f : K → L) (n : ℕ) : Chain K n →+ Chain L n := lift fun s => of (f ∘ s)

@[simp] theorem mapVertices_of (f : K → L) (s : Raw K n) : mapVertices f n (of s) = of (f ∘ s) := lift.of _ _

theorem boundary_mapVertices (f : K → L) (v : Chain K (n+1)) :
    boundary n (mapVertices f (n+1) v) = mapVertices f n (boundary n v) := by
  suffices h : (boundary n).comp (mapVertices f (n+1)) = (mapVertices f n).comp (boundary n) from DFunLike.congr_fun h v
  apply FreeAbelianGroup.lift.ext; intro s
  simp only [AddMonoidHom.comp_apply,mapVertices_of,boundary_of,map_sum,map_zsmul]
  rfl

/-- The prism between the simplicial maps given by f and g. -/
def prism (f g : K → L) : (m : ℕ) → Chain K m →+ Chain L (m+1)
  | 0 => 0
  | m+1 => lift fun s => cone (m+1) (f (s 0)) (mapVertices f _ (of s) - mapVertices g _ (of s) -
      prism f g m (boundary m (of s)))

@[simp] theorem prism_of (f g : K → L) (s : Raw K (n+1)) :
    prism f g _ (of s) = cone _ (f (s 0)) (mapVertices f _ (of s) - mapVertices g _ (of s) -
      prism f g n (boundary n (of s))) := lift.of _ _

theorem boundary_prism (f g : K → L) (n : ℕ) (v : Chain K (n+1)) :
    boundary (n+1) (prism f g (n+1) v) + prism f g n (boundary n v) = mapVertices f _ v - mapVertices g _ v := by
  induction n with
  | zero =>
    suffices h : (boundary 1).comp (prism f g 1) = (mapVertices f 1) - (mapVertices g 1) from by
      simpa [prism] using DFunLike.congr_fun h v
    apply FreeAbelianGroup.lift.ext; intro s
    simp only [AddMonoidHom.comp_apply,prism_of,AddMonoidHom.sub_apply]
    change boundary 1 (cone 1 (f (s 0)) (mapVertices f 1 (of s) - mapVertices g 1 (of s) - 0)) = _
    rw [sub_zero]
    have h0 : boundary 0 (mapVertices f 1 (of s) - mapVertices g 1 (of s)) = 0 := by
      simp only [map_sub,mapVertices_of,boundary_of,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,Fin.val_zero,pow_zero,one_zsmul,
        Subsingleton.elim (erase (f ∘ s) 0) (erase (g ∘ s) 0),sub_self]
    simpa only [h0,map_zero,add_zero] using boundary_cone (f (s 0)) (mapVertices f 1 (of s) - mapVertices g 1 (of s))
  | succ n ih =>
    suffices h : (boundary (n+2)).comp (prism f g (n+2)) + (prism f g (n+1)).comp (boundary (n+1)) =
        (mapVertices f (n+2)) - (mapVertices g (n+2)) from DFunLike.congr_fun h v
    apply FreeAbelianGroup.lift.ext; intro s
    simp only [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,prism_of]
    let t := mapVertices f _ (of s) - mapVertices g _ (of s) - prism f g (n+1) (boundary _ (of s))
    have ht : boundary (n+1) t = 0 := by
      simp only [t,map_sub,boundary_mapVertices]
      have H := ih (boundary _ (of s))
      rw [boundary_boundary,map_zero,add_zero] at H
      rw [H,sub_self]
    have H := boundary_cone (f (s 0)) t
    rw [ht,map_zero,add_zero] at H
    change boundary _ (cone _ (f (s 0)) t) + _ = _
    rw [H]; exact sub_add_cancel _ _

/-- Every vertex of the prism is one of the two images of a vertex of the input tuple. -/
theorem prism_mem (f g : K → L) (D : Set L) (n : ℕ) (s : Raw K (n+1))
    (hf : ∀ i, f (s i) ∈ D) (hg : ∀ i, g (s i) ∈ D) :
    prism f g _ (of s) ∈ AddSubgroup.closure (of '' {t : Raw L (n+2) | ∀ j, t j ∈ D}) := by
  let H (m) := AddSubgroup.closure (of '' {t : Raw L m | ∀ j, t j ∈ D})
  have gen {m} (t : Raw L m) (ht : ∀ j, t j ∈ D) : of t ∈ H m := AddSubgroup.subset_closure ⟨t,ht,rfl⟩
  have hc : H (n+1) ≤ (H (n+2)).comap (cone (n+1) (f (s 0))) := by
    apply (AddSubgroup.closure_le _).2; rintro _ ⟨t,ht,rfl⟩
    change cone _ _ (of t) ∈ H _
    rw [cone_of]; apply AddSubgroup.zsmul_mem; apply gen; intro j
    induction j using Fin.lastCases with
    | last => simpa [append] using hf 0
    | cast j => simpa [append] using ht j
  rw [prism_of]
  apply hc
  rw [mapVertices_of,mapVertices_of]
  apply (H _).sub_mem ((H _).sub_mem (gen _ hf) (gen _ hg))
  cases n with
  | zero => exact (H _).zero_mem
  | succ n =>
    rw [boundary_of,map_sum]; apply AddSubgroup.sum_mem; intro j _
    rw [map_zsmul]; apply AddSubgroup.zsmul_mem
    exact prism_mem f g D n (erase s j) (fun k => hf _) (fun k => hg _)

end
end Coherence.Chains
