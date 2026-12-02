import StationaryPH.Iteration.InternalRowExtension
import StationaryPH.Iteration.PairedInternalPoset
import StationaryPH.Forcing.DistributiveProjection

namespace Threading.Material
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {κ : Cardinal.{u}} {A : Type u} [AddCommGroup A]
private abbrev K (κ : Cardinal.{u}) := κ.ord.toType
private abbrev w (c : A ↪ ZFSet.{u}) (p : InternalApprox (κ := κ) M c) := p.1.code (entryCoding c)
private abbrev v (c : A ↪ ZFSet.{u}) (s : InternalPaired (κ := κ) M c) := pairedCode c s.1

theorem InternalApprox.posetIn (c : A ↪ ZFSet.{u}) (W : ZFCMinus M) (hR : internalCarrier M κ c ∈ M) :
    PosetIn M (w (κ := κ) (M := M) c) := by
  have h := (InternalApprox.range_code (M := M) (κ := κ) c).symm ▸ hR
  refine ⟨Subtype.prop,h,?_⟩
  apply W.relation_mem _ _ h h (fun a b => a ≤ b) (isSubset (.inl 1) (.inl 0)) (fun _ : Unit => ⟨_,W.empty_mem⟩)
  intro a b
  simpa only [realize_isSubset W.transitive,Sum.elim_inl,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Matrix.head_cons]
    using (Approx.code_subset (entryCoding c) (p := a.1) (q := b.1))

theorem InternalPaired.projection_lift (W : ZFCMinus M) (c : A ↪ ZFSet.{u}) (kM : Levy.ordinalSet κ ∈ M)
    (zeroM : c 0 ∈ M) (subM : groupSub c ∈ M) (p : InternalPaired (κ := κ) M c) (s : InternalApprox (κ := κ) M c)
    (hs : s ≤ projection c W p) : ∃ q ≤ p, projection c W q = s := by
  let q : Paired (K κ) A := ⟨s.1,p.1.extendRows s.1 hs,p.1.extendRows_trivializes s.1 hs⟩
  have pr : threadRows c p.1.rows ∈ M := (coordinates_mem W.transitive
    (W.insert_mem p.2 W.empty_mem) (ZFSet.mem_singleton.2 rfl)).2
  have hq : pairedCode c q ∈ M := W.pairCode_mem s.2 (extended_rows_mem W c kM zeroM subM p.1 s.1 hs pr s.2)
  exact ⟨⟨q,hq⟩,⟨hs,p.1.extendRows_old s.1 hs⟩,rfl⟩

/-- The intrinsic approximation forcing adds no sequences of length less than κ. -/
theorem internalApprox_noNewSequences (W : ZFCMinus M) (hr : κ.IsRegular) (kM : Levy.ordinalSet κ ∈ M)
    (c : A ↪ ZFSet.{u}) (coeff : ZFSet.range c ∈ M) (subM : groupSub c ∈ M) (rM : internalCarrier M κ c ∈ M)
    (G : Set (InternalApprox (κ := κ) M c)) (gen : GenericOver M (w c) G)
    (ambient : extension M (w c) G = Set.univ) : NoNewSequences M κ := by
  letI := Cardinal.toTypeOrderBot (aleph0_pos.trans_le hr.1).ne'
  letI := InternalApprox.orderTop (κ := κ) c W
  letI := InternalPaired.orderTop (κ := κ) c W
  have zeroM := W.transitive coeff (ZFSet.mem_range.2 ⟨0,rfl⟩)
  let π := InternalPaired.projection (κ := κ) c W
  have lift := InternalPaired.projection_lift W c kM zeroM subM
  have onto : Function.Surjective π := fun s => by
    obtain ⟨t,_,eq⟩ := lift ⊤ s (show s ≤ ⊤ from le_top)
    exact ⟨t,eq⟩
  let p := InternalApprox.posetIn c W rM
  let q := InternalPaired.posetIn c W hr.1 kM coeff rM
  have cl := internalPaired_closed c W hr kM zeroM
  have proj : graph (v c) (w c ∘ π) ∈ M := by
    have H := W.termImage_mem q.carrier ((Term.input (W := M) (v := v c)).pair Term.input.first)
    simpa only [v,pairedCode,firstCoord_pair] using H
  intro δ hd f a ha hf
  exact p.sequence_mem_of_projection W ((Approx.code_injective _).comp Subtype.val_injective) gen q
    ((pairedCode_injective c).comp Subtype.val_injective) cl π (InternalPaired.projection_mono c W) onto
    (fun s t h => by obtain ⟨s',hs,e⟩ := lift s t h; exact ⟨s',hs,e.le⟩) proj kM δ hd f a ha hf (ambient.symm ▸ trivial)

end
end Threading.Material
