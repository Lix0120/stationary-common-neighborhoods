import StationaryPH.Iteration.ApproximationName
import StationaryPH.Iteration.ViolationRows
import StationaryPH.Iteration.IntrinsicCollapse
import StationaryPH.Threading.CechNonvanishing

namespace Threading.Material
open Set Cardinal Coherence Forcing Forcing.SetFormula Extraction.InternalSets
universe u v
noncomputable section
variable {M V : Set ZFSet.{u}} {κ ν : Cardinal.{u}}
private abbrev A := ULift.{u} Coefficients
private abbrev K (κ : Cardinal.{u}) := κ.ord.toType

private theorem countable_group (W : ZFCMinus M) (hu : ℵ₀ < κ) (nn : NoNewSequences M κ) (hk : Levy.ordinalSet κ ∈ M)
    (B : Type u) [AddCommGroup B] [Countable B] : ∃ b : GroupIn M B, ∀ x, b.code x ∈ Levy.ordinalSet κ := by
  obtain ⟨j⟩ : Nonempty (B ↪ K κ) := (Cardinal.le_def _ _).1 ((mk_le_aleph0 (α := B)).trans (hu.le.trans_eq (mk_ord_toType κ).symm))
  let b : B ↪ ZFSet.{u} := ⟨vertex κ ∘ j,ordinalValue_injective.comp j.injective⟩
  have mem (i : B) : b i ∈ Levy.ordinalSet κ := ZFSet.mem_range.2 ⟨j i,rfl⟩
  have carrier := Levy.small_subset_of_noNewSequences W nn hk (x := ZFSet.range b) (fun _ h => by
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 h; exact mem i) ((card_range_le b).trans_lt (mk_le_aleph0.trans_lt hu))
  let s (i : B × B) := ZFSet.pair (prodCode b b i) (b (i.1-i.2))
  have sub : ZFSet.range s ∈ M := Levy.small_subset_of_noNewSequences W nn (W.prod_mem (W.prod_mem hk hk) hk) (by
    intro z hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hz
    exact ZFSet.pair_mem_prod.2 ⟨ZFSet.pair_mem_prod.2 ⟨mem _,mem _⟩,mem _⟩)
    ((card_range_le s).trans_lt (mk_le_aleph0.trans_lt hu))
  exact ⟨⟨b,carrier,sub⟩,mem⟩

/-- The generic family gives nonzero ordinal Čech cohomology with every nontrivial coefficient group. -/
theorem cech_two_in_extension (W : ZFCMinus M) (pw : Levy.HasPowerSet M) (hr : κ.IsRegular)
    (hu : ℵ₁ < κ) (hk : Levy.ordinalSet κ ∈ M) (nn : NoNewSequences M κ)
    (c : A.{u} ↪ ZFSet.{u}) (coeff : ZFSet.range c ∈ M)
    (rc : ZFSet.range (Approx.code (entryCoding (K := K κ) c)) ∈ M)
    (r : Set (Approx (K κ) A.{u})) (gr : GenericOver M (Approx.code (entryCoding c)) r)
    (ambient : extension M (Approx.code (entryCoding c)) r = Set.univ)
    (B : Type v) [AddCommGroup B] [Nontrivial B] : Nontrivial (CoverCech.ordinalCohomology κ.ord B 2) := by
  letI := Cardinal.toTypeOrderBot (aleph0_pos.trans_le hr.1).ne'
  letI : Countable Coefficients := coefficients_countable
  have hκ := aleph0_lt_aleph_one.trans hu
  let w := Approx.code (entryCoding (K := K κ) c)
  have hH := heightSets_mem c W hk rc
  let high := generic_heights W.transitive gr hH
  let Φ := genericTwo r high
  let e : A.{u} ≃+ Coefficients := AddEquiv.ulift
  apply nontrivial_ordinalCech_all_coefficients hr.1 (mapTwo e Φ) ((genericTwo_coherent high gr.dir).map e.toAddMonoidHom) _ B
  intro i ψ ht
  letI : Nontrivial (CyclicGroup i) := cyclic_nontrivial i
  letI : Countable (CyclicGroup i) := by
    change Countable (ZMod i.val)
    cases i.val with
    | zero => exact inferInstanceAs (Countable ℤ)
    | succ n => exact inferInstanceAs (Countable (Fin (n+1)))
  let L := ULift.{u} (CyclicGroup i)
  let e' : L ≃+ CyclicGroup i := AddEquiv.ulift
  let π : A.{u} →+ L := liftedProjection i
  let σ : L →+ A.{u} := e.symm.toAddMonoidHom.comp ((DirectSum.of CyclicGroup i).comp e'.toAddMonoidHom)
  obtain ⟨C,_⟩ := countable_group W hκ nn hk L
  have pm : graph c (C.code ∘ π) ∈ M := by
    apply Levy.small_subset_of_noNewSequences W nn (W.prod_mem coeff C.carrier)
    · intro t h
      obtain ⟨a,rfl⟩ := ZFSet.mem_range.1 h
      exact ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_range.2 ⟨a,rfl⟩,ZFSet.mem_range.2 ⟨π a,rfl⟩⟩
    · exact (card_range_le _).trans_lt ((mk_le_aleph0 (α := A.{u})).trans_lt hκ)
  have H := generic_projection hr hu π σ (fun x => e'.injective DFinsupp.single_eq_same)
    (positionCode ordinalPosition C.code) W (Approx.posetIn _ W rc) (Approx.code_injective _) gr hH
    (position_coordinates_mem W hk C.code C.carrier) (violation_rows_mem W pw hk C)
    (approximation_relation_mem W hk c C.code C.carrier rc π pm)
  obtain ⟨ψ',hψ⟩ := triviality_of_map e'.toAddMonoidHom e'.injective (mapTwo π Φ) ψ ht
  exact H.2.2 ψ' (ambient.symm ▸ trivial) hψ

private theorem collapse_facts (V₀ : ZFCMinus V) (pw : Levy.HasPowerSet V)
    (hn : ν.IsRegular) (hlt : ν < κ) (hk : Levy.ordinalSet κ ∈ V) :
    let D := Levy.collapse V₀ ν (aleph0_pos.trans_le hn.1) (Levy.ordinalSet ν) (Levy.ordinalSet κ)
    ∀ G : Set D.Condition, GenericOver V D.code G →
      let V₁ := extension V D.code G
      ZFCMinus V₁ ∧ Levy.HasPowerSet V₁ ∧ V ⊆ V₁ ∧ κ = Order.succ ν := by
  intro D G gen V₁
  have νV := V₀.transitive hk (Levy.mem_of_ordinal_of_size_lt (Levy.ordinalSet_isOrdinal ν) ((Levy.size_ordinalSet ν).trans_lt hlt))
  have carrier : D.carrier ∈ V := Levy.carrier_mem V₀ pw νV νV hk
  let p := D.posetIn V₀ carrier
  let W := p.extension_zfc V₀ D.code_injective gen
  have pow := Levy.extension_powerSet V₀ pw p D.code_injective gen
  have ground := ground_subset_extension V₀ (p.conditions ⊤) (gen.top_mem p)
  have succ := Levy.successor_in_extension V₀ hn.1 hlt hk carrier G gen
  exact ⟨W,pow,ground,Levy.eq_succ_of_collapsed W.transitive hlt succ.2.1.1 succ.2.2.2⟩

/-- A proposition in the successive Lévy and approximation extensions. -/
def InApproximationExtension (V₀ : ZFCMinus V) (hn : ν.IsRegular) (κ : Cardinal.{u})
    (c : A.{u} ↪ ZFSet.{u}) (Φ : Prop) : Prop :=
  let D := Levy.collapse V₀ ν (aleph0_pos.trans_le hn.1) (Levy.ordinalSet ν) (Levy.ordinalSet κ)
  ∀ G : Set D.Condition, GenericOver V D.code G →
    let V₁ := extension V D.code G
    let w := Approx.code (K := κ.ord.toType) (entryCoding c)
    let v := fun p : InternalApprox (κ := κ) V₁ c => w p.1
    ∀ r : Set (InternalApprox (κ := κ) V₁ c), GenericOver V₁ v r → extension V₁ v r = Set.univ → Φ

/-- The Čech conclusion of Theorem 1.3 for the two successive generic extensions. -/
theorem cech_two_after_collapse (V₀ : ZFCMinus V) (pw : Levy.HasPowerSet V)
    (hn : ν.IsRegular) (hu : ℵ₁ ≤ ν) (hlt : ν < κ) (hk : Levy.ordinalSet κ ∈ V)
    (c : A.{u} ↪ ZFSet.{u}) (coeff : ZFSet.range c ∈ V) (subV : groupSub c ∈ V)
    (B : Type v) [AddCommGroup B] [Nontrivial B] :
    InApproximationExtension V₀ hn κ c (Nontrivial (CoverCech.ordinalCohomology κ.ord B 2)) := by
  unfold InApproximationExtension
  intro D G gen V₁ w v r gr ambient
  let facts := collapse_facts V₀ pw hn hlt hk G gen
  let genR := intrinsic_collapse_generic V₀ pw hn hlt hk c coeff subV G gen r gr ambient
  exact cech_two_in_extension facts.1 facts.2.1 (Eq.subst (motive := Cardinal.IsRegular) facts.2.2.2.symm (isRegular_succ hn.1))
    (hu.trans_lt hlt) (facts.2.2.1 hk) genR.1 c (facts.2.2.1 coeff) genR.2.1 (Subtype.val '' r)
    genR.2.2.1 genR.2.2.2.2 B

private theorem succ_one : Order.succ (1 : Ordinal.{u}) = 2 := by
  rw [Order.succ_eq_add_one]
  norm_num

private theorem succ_two : Order.succ (2 : Ordinal.{u}) = 3 := by
  rw [Order.succ_eq_add_one]
  norm_num

private theorem aleph_two_regular : (ℵ_ 2 : Cardinal.{u}).IsRegular :=
  succ_one ▸ isRegular_aleph_succ 1

/-- The degree-two assertion of Theorem 1.3 at ℵ₃ in the successive generic extensions. -/
theorem cech_two_aleph_three (V₀ : ZFCMinus V) (pw : Levy.HasPowerSet V)
    (hlt : ℵ_ 2 < κ) (hk : Levy.ordinalSet κ ∈ V)
    (c : A.{u} ↪ ZFSet.{u}) (coeff : ZFSet.range c ∈ V) (subV : groupSub c ∈ V)
    (B : Type v) [AddCommGroup B] [Nontrivial B] :
    InApproximationExtension V₀ (ν := ℵ_ 2) aleph_two_regular κ c
      (κ = ℵ_ 3 ∧ Nontrivial (CoverCech.ordinalCohomology (ℵ_ 3 : Cardinal.{u}).ord B 2)) := by
  unfold InApproximationExtension
  intro D G gen V₁ w v r gr ambient
  have hn : (ℵ_ 2 : Cardinal.{u}).IsRegular := aleph_two_regular
  have hν : (ℵ₁ : Cardinal.{u}) ≤ ℵ_ 2 := aleph_le_aleph.2 (by norm_num)
  have eqn : κ = ℵ_ 3 := (collapse_facts V₀ pw hn hlt hk G gen).2.2.2.trans (by simpa only [succ_two] using (aleph_succ.{u} 2).symm)
  refine ⟨eqn,?_⟩
  have nonzero := cech_two_after_collapse V₀ pw hn hν hlt hk c coeff subV B G gen r gr ambient
  rwa [eqn] at nonzero

/-- Over an ω-closed ground, the coefficient presentation may be chosen in the ground. -/
theorem cech_two_of_closedOmega (V₀ : ZFCMinus V) (pw : Levy.HasPowerSet V) (closed : ClosedOmega V)
    (hlt : ℵ_ 2 < κ) (hk : Levy.ordinalSet κ ∈ V) :
    ∃ c : A.{u} ↪ ZFSet.{u}, ZFSet.range c ∈ V ∧ groupSub c ∈ V ∧
      ∀ (B : Type v) [AddCommGroup B] [Nontrivial B],
        InApproximationExtension V₀ (ν := ℵ_ 2) aleph_two_regular κ c
          (Nontrivial (CoverCech.ordinalCohomology (ℵ_ 3 : Cardinal.{u}).ord B 2) ∧
            ¬ Partition.PH (ℵ_ 3 : Cardinal.{u}).ord.toType 2 ℕ) := by
  letI : Countable Coefficients := coefficients_countable
  have hlt' : ℵ₁ < κ := (aleph_le_aleph.2 (show (1 : Ordinal.{u}) ≤ 2 by norm_num)).trans_lt hlt
  have home := V₀.transitive hk (Levy.mem_of_ordinal_of_size_lt (Levy.ordinalSet_isOrdinal ℵ₁)
    ((Levy.size_ordinalSet ℵ₁).trans_lt hlt'))
  have seq := Levy.closedSequences_alephOne V₀ hlt'.le hk closed
  have nn : NoNewSequences V ℵ₁ := fun δ hd f a ha hf => seq δ hd f (fun i => V₀.transitive ha (hf i))
  obtain ⟨b,_⟩ := countable_group V₀ aleph0_lt_aleph_one nn home A.{u}
  refine ⟨b.code,b.carrier,b.sub,?_⟩
  intro B _ _
  unfold InApproximationExtension
  intro D G gen V₁ w v r gr ambient
  have nz := (cech_two_aleph_three V₀ pw hlt hk b.code b.carrier b.sub B G gen r gr ambient).2
  refine ⟨nz,fun ph => ?_⟩
  haveI : Subsingleton (CoverCech.ordinalCohomology (ℵ_ 3 : Cardinal.{u}).ord B 2) :=
    CoverCech.ordinal_subsingleton_of_ph (n := 1) (aleph0_le_aleph 3) ph
  obtain ⟨x,y,ne⟩ := nz
  exact ne (Subsingleton.elim x y)

end
end Threading.Material
