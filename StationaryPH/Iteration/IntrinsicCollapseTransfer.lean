import StationaryPH.Iteration.InternalPosets
import StationaryPH.Iteration.QuotientGeneric
import StationaryPH.Levy.SmallPreservationPower

namespace Forcing
open Set
universe u
variable {P Q : Type u}

/-- The image of a name under the map e on conditions, by recursion on rank. -/
def Name.mapCondition (e : P → Q) : Name P → Name Q
  | .mk I child cond => .mk I (fun i => (child i).mapCondition e) (e ∘ cond)

theorem Name.code_mapCondition (e : P → Q) (w : Q → ZFSet.{u}) (a : Name P) :
    (a.mapCondition e).code w = a.code (w ∘ e) := by
  induction a with | mk I child cond ih => simp only [mapCondition,code,ih,Function.comp_apply]

theorem Name.val_mapCondition (e : P → Q) {G : Set P} {H : Set Q} (he : ∀ p, e p ∈ H ↔ p ∈ G) (a : Name P) :
    (a.mapCondition e).val H = a.val G := by
  induction a with | mk I child cond ih =>
    apply ZFSet.ext; intro z; rw [mapCondition,mem_val_iff_tag,mem_val_iff_tag]
    exact ⟨fun ⟨i,hi,hz⟩ => ⟨i,(he _).1 hi,(ih i).symm.trans hz⟩,
      fun ⟨i,hi,hz⟩ => ⟨i,(he _).2 hi,(ih i).trans hz⟩⟩

/-- An equivalent presentation of the conditions with the same codes gives the same extension. -/
theorem extension_equiv (M : Set ZFSet.{u}) (w : Q → ZFSet.{u}) (e : P ≃ Q) (G : Set P) :
    extension M (w ∘ e) G = extension M w (e '' G) := by
  have h (p : P) : e p ∈ e '' G ↔ p ∈ G := e.injective.mem_set_image
  apply Set.Subset.antisymm
  · rintro _ ⟨a,ha,rfl⟩
    exact ⟨a.mapCondition e,(a.code_mapCondition e w).symm ▸ ha,a.val_mapCondition e h⟩
  · rintro _ ⟨a,ha,rfl⟩
    have hs (q : Q) : e.symm q ∈ G ↔ q ∈ e '' G := by simp
    have eq : (w ∘ e) ∘ e.symm = w := by funext q; simp
    exact ⟨a.mapCondition e.symm,by rw [Name.code_mapCondition,eq]; exact ha,a.val_mapCondition e.symm hs⟩
end Forcing

namespace Threading.Material
open Set Cardinal FirstOrder Levy Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {κ : Cardinal.{u}} {A : Type u} [AddCommGroup A]

private theorem entrySet_mem (W : ZFCMinus M) {k d : ZFSet.{u}} (hk : k ∈ M) (hd : d ∈ M) :
    entrySet k d ∈ M := union_mem_model W.separationReplacement
      (W.prod_mem (W.insert_mem W.empty_mem W.empty_mem) hk) (W.prod_mem (W.prod_mem hk hk) (W.prod_mem hk hd))

/-- The approximation forcing in M, by Power Set and Separation on its possible entries. -/
theorem internalCarrier_mem (W : ZFCMinus M) (pw : HasPowerSet M) (kM : ordinalSet κ ∈ M)
    (c : A ↪ ZFSet.{u}) (coeff : ZFSet.range c ∈ M) (subM : groupSub c ∈ M) :
    internalCarrier M κ c ∈ M := by
  let B := powerIn M (entrySet (ordinalSet κ) (ZFSet.range c))
  let w := Approx.code (K := κ.ord.toType) (entryCoding c)
  let ρ : Fin 5 → M := ![⟨_,kM⟩,⟨_,coeff⟩,⟨_,subM⟩,⟨_,W.empty_mem⟩,⟨_,W.infinity⟩]
  let φ : Fml (Unit ⊕ Fin 5) := conditionF (.inl ()) (.inr 0) (.inr 1) (.inr 2) (.inr 3) (.inr 4)
  have h := W.toSeparation.sep_mem W.transitive φ ρ (pw _ (entrySet_mem W kM coeff)) (fun z => z ∈ ZFSet.range w) (by
    intro z _
    exact (realize_conditionF W _ _ _ _ _ _ _ rfl rfl).trans ((condition_iff c z.1).trans ZFSet.mem_range.symm))
  have eq : B.sep (· ∈ ZFSet.range w) = internalCarrier M κ c := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_sep,internalCarrier,ZFSet.mem_sep,mem_powerIn]
    refine ⟨fun h => ⟨h.2,h.1.2⟩,fun ⟨h,hM⟩ => ⟨⟨?_,hM⟩,h⟩⟩
    obtain ⟨p,rfl⟩ := ZFSet.mem_range.1 h
    exact code_subset_entrySet c p
  exact eq ▸ h

/-- With no new sequences of length below κ, each ambient approximation is coded in M. -/
theorem approximation_mem_of_noNew (W : ZFCMinus M) (hu : ℵ₀ < κ) (kM : ordinalSet κ ∈ M)
    (c : A ↪ ZFSet.{u}) (coeff : ZFSet.range c ∈ M) (nn : NoNewSequences M κ) (p : Approx κ.ord.toType A) :
    p.code (entryCoding c) ∈ M :=
  small_subset_of_noNewSequences W nn (entrySet_mem W kM coeff) (code_subset_entrySet c p) (size_code hu c p)

/-- The inclusion of the internal forcing into the ambient one identifies the generic filters and their extensions. -/
theorem approximation_transfer (W : ZFCMinus M) (hu : ℵ₀ < κ) (kM : ordinalSet κ ∈ M)
    (c : A ↪ ZFSet.{u}) (coeff : ZFSet.range c ∈ M) (rM : internalCarrier M κ c ∈ M)
    (nn : NoNewSequences M κ) (r : Set (InternalApprox (κ := κ) M c)) :
    let w := Approx.code (K := κ.ord.toType) (entryCoding c)
    let v := fun p : InternalApprox (κ := κ) M c => w p.1
    GenericOver M v r → ZFSet.range w ∈ M ∧ GenericOver M w (Subtype.val '' r) ∧
      ∀ T : Set ZFSet.{u}, extension T v r = extension T w (Subtype.val '' r) := by
  intro w v gen
  have mem := approximation_mem_of_noNew W hu kM c coeff nn
  let e : InternalApprox (κ := κ) M c ≃o Approx κ.ord.toType A :=
    { toFun := Subtype.val, invFun := fun p => ⟨p,mem p⟩,left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
  have eq : ZFSet.range w = internalCarrier M κ c := by
    apply ZFSet.ext; intro z; rw [internalCarrier,ZFSet.mem_sep]
    refine ⟨fun hz => ⟨hz,?_⟩,And.left⟩
    obtain ⟨p,rfl⟩ := ZFSet.mem_range.1 hz; exact mem p
  exact ⟨eq.symm ▸ rM,Projection.generic_iso e gen,fun T => extension_equiv T w e.toEquiv r⟩

end
end Threading.Material
