import StationaryPH.Iteration.SmallSubsets
import StationaryPH.Iteration.FixedConditions

namespace Threading.Material
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {κ : Cardinal.{u}} {A : Type u} [AddCommGroup A]

abbrev entrySet (k d : ZFSet.{u}) :=
  ZFSet.prod ({∅} : ZFSet) k ∪ ZFSet.prod (ZFSet.prod k k) (ZFSet.prod k d)

theorem code_subset_entrySet (c : A ↪ ZFSet.{u}) (p : Approx κ.ord.toType A) :
    p.code (entryCoding c) ⊆ entrySet (Levy.ordinalSet κ) (ZFSet.range c) := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_subsetCode.1 hx
  cases i with
  | inl i => exact ZFSet.mem_union.2 (Or.inl (ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_singleton.2 rfl,ZFSet.mem_range.2 ⟨i,rfl⟩⟩))
  | inr t => exact ZFSet.mem_union.2 (Or.inr (ZFSet.pair_mem_prod.2
      ⟨ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_range.2 ⟨t.a,rfl⟩,ZFSet.mem_range.2 ⟨t.b,rfl⟩⟩,
       ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_range.2 ⟨t.x.1,rfl⟩,ZFSet.mem_range.2 ⟨t.value,rfl⟩⟩⟩))

/-- The two-coherent approximation forcing computed in M. -/
def internalCarrier (M : Set ZFSet.{u}) (κ : Cardinal.{u}) (c : A ↪ ZFSet.{u}) :=
  (ZFSet.range (fun p : Approx κ.ord.toType A => p.code (entryCoding c))).sep (· ∈ M)

theorem hereditary_internalConditions (W : ZFCMinus M) (hr : κ.IsRegular) (hu : ℵ₀ < κ)
    (kM : Levy.ordinalSet κ ∈ M) {b : ZFSet.{u}} (hb : b ∈ hereditarySets M κ.ord.toType)
    (bound : ∀ t ∈ M, (∃ d ∈ Levy.ordinalSet κ, t ⊆ d) → t ∈ b)
    (c : A ↪ ZFSet.{u}) (hd : ZFSet.range c ∈ hereditarySets M κ.ord.toType) (hsubM : groupSub c ∈ M) :
    internalCarrier M κ c ∈ hereditarySets M κ.ord.toType := by
  let H := hereditarySets M κ.ord.toType
  let W₀ := hereditary_model W hu.le kM
  have hk : Levy.ordinalSet κ ∈ H := hereditary_carrier W hu.le kM
  let d := ZFSet.range c
  have dom := W₀.prod_mem (W₀.prod_mem hd hd) hd
  have sub' : groupSub c ⊆ ZFSet.prod (ZFSet.prod d d) d := by
    intro x hx
    obtain ⟨⟨a,b⟩,rfl⟩ := ZFSet.mem_range.1 hx
    exact ZFSet.pair_mem_prod.2 ⟨ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_range.2 ⟨a,rfl⟩,ZFSet.mem_range.2 ⟨b,rfl⟩⟩,
      ZFSet.mem_range.2 ⟨a-b,rfl⟩⟩
  have hg : groupSub c ∈ H := hereditary_of_subset W dom hsubM sub'
  have hentry : entrySet (Levy.ordinalSet κ) d ∈ H := union_mem_model W₀.separationReplacement
    (W₀.prod_mem (W₀.insert_mem W₀.empty_mem W₀.empty_mem) hk) (W₀.prod_mem (W₀.prod_mem hk hk) (W₀.prod_mem hk hd))
  obtain ⟨B,hB,cover⟩ := Levy.internal_small_subsets_cover W hr kM hentry hb bound
  let ρ : Fin 5 → H := ![⟨_,hk⟩,⟨_,hd⟩,⟨_,hg⟩,⟨_,W₀.empty_mem⟩,⟨_,W₀.infinity⟩]
  let φ : Fml (Unit ⊕ Fin 5) := conditionF (.inl ()) (.inr 0) (.inr 1) (.inr 2) (.inr 3) (.inr 4)
  let v (p : Approx κ.ord.toType A) := p.code (entryCoding c)
  have sep := W₀.toSeparation.sep_mem W₀.transitive φ ρ hB (fun s => s ∈ ZFSet.range v) (by
    intro s _
    exact (realize_conditionF W₀ _ _ _ _ _ _ _ rfl rfl).trans ((condition_iff c s.1).trans ZFSet.mem_range.symm))
  have eq : B.sep (fun s => s ∈ ZFSet.range v) = internalCarrier M κ c := by
    apply ZFSet.ext
    intro s
    rw [ZFSet.mem_sep,internalCarrier,ZFSet.mem_sep]
    refine ⟨fun h => ⟨h.2,hereditarySets_subset W (W₀.transitive hB h.1)⟩,fun ⟨hs,hsM⟩ => ⟨?_,hs⟩⟩
    obtain ⟨p,rfl⟩ := ZFSet.mem_range.1 hs
    exact cover _ hsM (code_subset_entrySet c p) (size_code hu c p)
  exact eq ▸ sep


/-- If M contains the short sequences, the same poset gives all ambient approximations. -/
theorem hereditary_conditions [Countable A] (W : ZFCMinus M) (hr : κ.IsRegular) (hu : ℵ₀ < κ)
    (kM : Levy.ordinalSet κ ∈ M) (nn : NoNewSequences M κ)
    {b : ZFSet.{u}} (hb : b ∈ hereditarySets M κ.ord.toType)
    (bound : ∀ t ∈ M, (∃ d ∈ Levy.ordinalSet κ, t ⊆ d) → t ∈ b)
    (c : A ↪ ZFSet.{u}) (hc : ∀ a, c a ∈ Levy.ordinalSet κ) :
    ZFSet.range (fun p : Approx κ.ord.toType A => p.code (entryCoding c)) ∈ hereditarySets M κ.ord.toType := by
  let k := Levy.ordinalSet κ
  have sub : ZFSet.range c ⊆ k := by
    intro x hx
    obtain ⟨a,rfl⟩ := ZFSet.mem_range.1 hx
    exact hc a
  have hd := Levy.small_subset_of_noNewSequences W nn kM sub ((card_range_le c).trans_lt (mk_le_aleph0.trans_lt hu))
  have hg : groupSub c ∈ M := by
    apply Levy.small_subset_of_noNewSequences W nn (W.prod_mem (W.prod_mem kM kM) kM)
    · intro x hx
      obtain ⟨⟨a,b⟩,rfl⟩ := ZFSet.mem_range.1 hx
      exact ZFSet.pair_mem_prod.2 ⟨ZFSet.pair_mem_prod.2 ⟨hc a,hc b⟩,hc (a-b)⟩
    · exact (card_range_le (fun t : A × A => ZFSet.pair (prodCode c c t) (c (t.1-t.2)))).trans_lt
        ((mk_le_aleph0 (α := A × A)).trans_lt hu)
  have internal := hereditary_internalConditions W hr hu kM hb bound c
    (hereditary_of_subset W (hereditary_carrier W hu.le kM) hd sub) hg
  have block : entrySet k (ZFSet.range c) ∈ M := union_mem_model W.separationReplacement
    (W.prod_mem (W.insert_mem W.empty_mem W.empty_mem) kM) (W.prod_mem (W.prod_mem kM kM) (W.prod_mem kM hd))
  convert internal using 1
  apply ZFSet.ext
  intro x
  rw [internalCarrier,ZFSet.mem_sep]
  refine ⟨fun hx => ⟨hx,?_⟩,And.left⟩
  obtain ⟨p,rfl⟩ := ZFSet.mem_range.1 hx
  exact Levy.small_subset_of_noNewSequences W nn block (code_subset_entrySet c p) (size_code hu c p)

end
end Threading.Material
