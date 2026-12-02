import StationaryPH.Levy.Ground
import StationaryPH.Iteration.NodeEnumeration
import StationaryPH.Levy.StationaryFormula
import StationaryPH.Levy.NoNewSubsets

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {κ : Cardinal.{u}}

private theorem preimageFamily {H : Set ZFSet.{u}} (W : ZFCMinus H) {z R b : ZFSet.{u}}
    (hz : z ∈ H) (hr : R ∈ H) (hb : b ∈ H) :
    ∃ B ∈ H, ∀ a ∈ b, preimageAlong z R a ∈ B := by
  let φ : Fml (Unit ⊕ (Unit ⊕ Bool)) := allSets fun j t =>
    (isMem t (j (.inr (.inl ())))).iff (memPreimage t (j (.inr (.inr false)))
      (j (.inr (.inr true))) (j (.inl ())))
  let ρ : Bool → H := Bool.rec ⟨z,hz⟩ ⟨R,hr⟩
  let f (x : b.toSet) : H := ⟨preimageAlong z R x, preimageAlong_mem_model W.separationReplacement hz hr (W.transitive hb x.2)⟩
  have h := replacement W.transitive W.toSeparation W.toCollection φ ρ ⟨b,hb⟩ f (by
    intro x y
    simp only [φ,realize_allSets,Language.Formula.realize_iff,realize_isMem,realize_memPreimage W.transitive,
      extend,Sum.elim_inl,Sum.elim_inr]
    change (∀ t : H, t.1 ∈ y.1 ↔ t.1 ∈ (f x).1) ↔ y = f x
    exact ⟨fun q => Subtype.ext (ext_on (fun _ => W.transitive y.2) (fun _ => W.transitive (f x).2) q),
      fun q _ => q ▸ Iff.rfl⟩)
  exact ⟨_,h,fun a ha => ZFSet.mem_range.2 ⟨⟨a,ha⟩,rfl⟩⟩

/-- A hereditary bound for the subsets of z of size less than κ. -/
theorem internal_small_subsets_cover (W : ZFCMinus M) (hr : κ.IsRegular) (kM : ordinalSet κ ∈ M)
    {z b : ZFSet.{u}} (hz : z ∈ hereditarySets M κ.ord.toType)
    (hb : b ∈ hereditarySets M κ.ord.toType)
    (bound : ∀ t ∈ M, (∃ d ∈ ordinalSet κ, t ⊆ d) → t ∈ b) :
    ∃ B ∈ hereditarySets M κ.ord.toType, ∀ t ∈ M, t ⊆ z → size t < κ → t ∈ B := by
  let H := hereditarySets M κ.ord.toType
  let W₀ := hereditary_model W hr.aleph0_le kM
  let I := Shrink.{u} z.toSet
  let c : I ↪ ZFSet.{u} := ⟨groundElement z,Subtype.val_injective.comp (equivShrink _).symm.injective⟩
  have ran : ZFSet.range c = z := range_groundElement z
  obtain ⟨idx,hi⟩ := rank_graph_of_hereditary W c (ran.symm ▸ hz)
  let o : I ↪ ZFSet.{u} := ⟨vertex κ ∘ idx,ordinalValue_injective.comp idx.injective⟩
  let R := graph c o
  have coord (i : I) : c i ∈ z := ((equivShrink _).symm i).2
  have hr' : R ∈ H := hereditary_of_subset W (hereditary_product W hr.aleph0_le kM hz
    (hereditary_carrier W hr.aleph0_le kM)) hi (by
      intro x hx
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hx
      exact ZFSet.pair_mem_prod.2 ⟨coord i,ZFSet.mem_range.2 ⟨idx i,rfl⟩⟩)
  obtain ⟨B,hB,pre⟩ := preimageFamily W₀ hz hr' hb
  refine ⟨B,hB,?_⟩
  intro t htM ht hs
  let D := {i : I | c i ∈ t}
  have hD : subsetCode c D = t := by
    apply ZFSet.ext
    intro x
    rw [mem_subsetCode]
    exact ⟨fun ⟨_,h,e⟩ => e ▸ h,fun h => by
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 (ran.symm ▸ ht h)
      exact ⟨i,h,rfl⟩⟩
  have hd : #D < κ := (size_subsetCode c D).symm.trans_lt (hD ▸ hs)
  obtain ⟨α,hα⟩ := upperBound hr hd (fun i : D => idx i)
  let T := subsetCode o D
  have hT : T ⊆ vertex κ α := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_subsetCode.1 hx
    exact ordinalValue_mem_of_lt (hα ⟨i,hi⟩)
  have hTM : T ∈ M := by
    have h := W.termImage_mem (v := fun a : D => c a) (show ZFSet.range (fun a : D => c a) ∈ M from (show subsetCode c D ∈ M from hD.symm ▸ htM))
      (Term.app (.param hi) .input)
    change ZFSet.range (fun a : D => valueAt R (c a)) ∈ M at h
    simpa only [show ∀ a : D, valueAt R (c a) = o a from fun a => valueAt_graph c.injective a] using h
  have eq : preimageAlong z R T = t := by
    apply ZFSet.ext
    intro x
    rw [mem_preimageAlong]
    constructor
    · rintro ⟨hx,hi⟩
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 (ran.symm ▸ hx)
      rw [show valueAt R (c i) = o i from valueAt_graph c.injective i] at hi
      exact (val_mem_subsetCode o.injective).1 hi
    · intro hx
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 (ran.symm ▸ ht hx)
      exact ⟨coord i,(valueAt_graph (f := o) c.injective i).symm ▸ (val_mem_subsetCode o.injective).2 (show i ∈ D from hx)⟩
  exact eq ▸ pre T (bound T hTM ⟨_,ZFSet.mem_range.2 ⟨α,rfl⟩,hT⟩)

theorem small_subsets_cover (W : ZFCMinus M) (hr : κ.IsRegular) (kM : ordinalSet κ ∈ M)
    (nn : NoNewSequences M κ) {z b : ZFSet.{u}} (hz : z ∈ hereditarySets M κ.ord.toType)
    (hb : b ∈ hereditarySets M κ.ord.toType)
    (bound : ∀ t ∈ M, (∃ d ∈ ordinalSet κ, t ⊆ d) → t ∈ b) :
    ∃ B ∈ hereditarySets M κ.ord.toType, ∀ t ⊆ z, size t < κ → t ∈ B := by
  obtain ⟨B,hB,cov⟩ := internal_small_subsets_cover W hr kM hz hb bound
  exact ⟨B,hB,fun t sub hs => cov t (small_subset_of_noNewSequences W nn (hereditarySets_subset W hz) sub hs) sub hs⟩

end
end Levy
