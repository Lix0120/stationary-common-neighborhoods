import StationaryPH.Forcing.SeedRange

namespace Forcing
open Set Cardinal Extraction Extraction.InternalSets
open scoped InitialSeg
universe u v
noncomputable section

theorem ordinalValue_principal {A B : Type u} [LinearOrder A] [WellFoundedLT A]
    [LinearOrder B] [WellFoundedLT B] (e : A <i B) (a : A) :
    ordinalValue (e a) = ordinalValue a := by
  induction a using (wellFounded_lt (α := A)).induction with
  | h a ih =>
    apply ZFSet.ext
    intro z
    rw [mem_ordinalValue_iff,mem_ordinalValue_iff]
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨t,rfl⟩ := e.mem_range_of_rel hb
      have ht := e.map_rel_iff.1 hb
      exact ⟨t,ht,(ih t ht).symm⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨e b,e.map_rel_iff.2 hb,ih b hb⟩

theorem range_ordinalValue_principal {A B : Type u} [LinearOrder A] [WellFoundedLT A]
    [LinearOrder B] [WellFoundedLT B] (e : A <i B) :
    ZFSet.range (ordinalValue (K := A)) = ordinalValue e.top := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_range,mem_ordinalValue_iff]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨e a,e.lt_top a,ordinalValue_principal e a⟩
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨a,rfl⟩ := e.mem_range_of_rel_top hb
    exact ⟨a,(ordinalValue_principal e a).symm⟩

private theorem mem_natCode (n : ℕ) (z : ZFSet.{u}) :
    z ∈ natCode n ↔ ∃ m < n, natCode m = z := by
  induction n with
  | zero => change z ∈ (∅ : ZFSet) ↔ _; simp
  | succ n ih =>
    rw [Coding.natCode_succ,ZFSet.mem_insert_iff,ih]
    constructor
    · rintro (he | ⟨m,hm,he⟩)
      · exact ⟨n,by omega,he.symm⟩
      · exact ⟨m,by omega,he⟩
    · rintro ⟨m,hm,he⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
      · exact Or.inr ⟨m,h,he⟩
      · exact Or.inl he.symm

local instance : WellFoundedLT (ULift.{u} ℕ) :=
  ⟨InvImage.wf ULift.down Nat.lt_wfRel.wf⟩

theorem ordinalValue_nat (n : ℕ) : ordinalValue (ULift.up.{u} n) = natCode.{u} n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply ZFSet.ext; intro z
    rw [mem_ordinalValue_iff,mem_natCode]
    constructor
    · rintro ⟨⟨m⟩,hm,rfl⟩; exact ⟨m,hm,(ih m hm).symm⟩
    · rintro ⟨m,hm,rfl⟩; exact ⟨⟨m⟩,hm,ih m hm⟩

theorem ordinalValue_orderIso {A B : Type u} [LinearOrder A] [WellFoundedLT A]
    [LinearOrder B] [WellFoundedLT B] (e : A ≃o B) (a : A) : ordinalValue (e a) = ordinalValue a := by
  induction a using (wellFounded_lt (α := A)).induction with
  | h a ih =>
    apply ZFSet.ext; intro z
    rw [mem_ordinalValue_iff,mem_ordinalValue_iff]
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨t,rfl⟩ := e.surjective b
      exact ⟨t,e.lt_iff_lt.1 hb,(ih t (e.lt_iff_lt.1 hb)).symm⟩
    · rintro ⟨b,hb,rfl⟩; exact ⟨e b,e.lt_iff_lt.2 hb,ih b hb⟩

private abbrev omegaType : Ordinal.{u} := Ordinal.type ((· < ·) : ULift.{u} ℕ → _ → Prop)

private def omegaIso : omegaType.{u}.toType ≃o ULift.{u} ℕ :=
  OrderIso.ofRelIsoLT (Classical.choice (Ordinal.type_eq.mp (Ordinal.type_toType omegaType)))

private theorem omegaType_lt {μ : Cardinal.{u}} (hu : ℵ₀ < μ) : omegaType < μ.ord := by
  apply Cardinal.lt_ord.2
  simpa [omegaType,Ordinal.card_type] using hu

theorem closedOmega_of_closedSequences {μ : Cardinal.{u}} {W : Set ZFSet.{u}}
    (hu : ℵ₀ < μ) (hW : ClosedSequences W μ) : ClosedOmega W := by
  intro f hf
  let e := omegaIso.{u}
  have hval (x : omegaType.{u}.toType) : ordinalValue x = natCode.{u} (e x).down :=
    (ordinalValue_orderIso e x).symm.trans (ordinalValue_nat (e x).down)
  have h := hW omegaType (omegaType_lt hu) (fun x => f (e x).down) (fun x => hf _)
  have he : graph ordinalValue (fun x => f (e x).down) = graph natCode f := by
    apply ZFSet.ext; intro z
    simp only [graph,ZFSet.mem_range]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨(e x).down,congrArg (fun a => ZFSet.pair a _) (hval x).symm⟩
    · rintro ⟨n,rfl⟩
      exact ⟨e.symm (ULift.up n),by simp only [hval,e.apply_symm_apply]⟩
  exact he ▸ h

namespace SeedSystem
variable {κ : Cardinal.{u}} {W : Set ZFSet.{u}} {L : Type v}
variable {Q : Type u} [Preorder Q] [OrderTop Q] (S : SeedSystem κ W L Q)

private theorem union_null_principal {A : Type u} [LinearOrder A] [WellFoundedLT A]
    (e : A <i κ.ord.toType) (f : A → subsets S.ops S.carrier_mem)
    (hg : graph ordinalValue (fun a => subsetCode (vertex κ) (f a).1) ∈ W) (hf : ∀ a, f a ∈ S.ideal) :
    ∃ a ∈ S.ideal, a.1 = ⋃ i, (f i).1 := by
  have hd : vertex κ e.top ∈ W :=
    S.ops.transitive S.carrier_mem (mem_subsetCode.2 ⟨_,trivial,rfl⟩)
  apply S.union_null ordinalValue ordinalValue_injective ((range_ordinalValue_principal e).symm ▸ hd) _ _ f hg hf
  · intro l; rw [range_ordinalValue_principal e]; exact (S.lifts l).fixed _
  · intro l i; rw [← ordinalValue_principal e i]; exact (S.lifts l).fixed _

/-- The <μ-completeness of the seed ideal for internal sequences, for μ ≤ κ. -/
theorem completeOnSequences {μ : Cardinal.{u}} (hμ : μ ≤ κ) :
    CompleteOnSequences S.ops.toSetOperations ordinalValue_injective S.carrier_mem S.ideal μ := by
  intro δ hδ f hg hf
  exact S.union_null_principal (Ordinal.principalSegToType (hδ.trans_le (Cardinal.ord_le_ord.2 hμ))) f hg hf

theorem countable_union_null (hu : ℵ₀ < κ) (f : ℕ → subsets S.ops S.carrier_mem)
    (hg : graph natCode (fun n => subsetCode (vertex κ) (f n).1) ∈ W) (hf : ∀ n, f n ∈ S.ideal) :
    ∃ a ∈ S.ideal, a.1 = ⋃ n, (f n).1 := by
  let A := ULift.{u} ℕ
  obtain ⟨e⟩ : Nonempty (A <i κ.ord.toType) := Ordinal.type_lt_iff.mp (by
    rw [Ordinal.type_toType,Cardinal.lt_ord,Ordinal.card_type]
    simpa [A] using hu)
  have hval (n : ℕ) : ordinalValue (e (ULift.up n)) = natCode.{u} n :=
    (ordinalValue_principal e (ULift.up n)).trans (ordinalValue_nat n)
  have he : ZFSet.range natCode.{u} = vertex κ e.top := by
    change ZFSet.range natCode.{u} = ordinalValue e.top
    rw [← range_ordinalValue_principal e]
    apply ZFSet.ext; intro z
    rw [ZFSet.mem_range,ZFSet.mem_range]
    exact ⟨fun ⟨n,h⟩ => ⟨ULift.up n,(ordinalValue_nat n).trans h⟩,
      fun ⟨⟨n⟩,h⟩ => ⟨n,(ordinalValue_nat n).symm.trans h⟩⟩
  have hd : vertex κ e.top ∈ W := S.ops.transitive S.carrier_mem (mem_subsetCode.2 ⟨_,trivial,rfl⟩)
  apply S.union_null natCode Coding.natCode_injective (he.symm ▸ hd) _ _ f hg hf
  · intro l; rw [he]; exact (S.lifts l).fixed _
  · intro l n; rw [← hval n]; exact (S.lifts l).fixed _

/-- The seed-ideal hypotheses (1)–(2) used by local extraction. -/
theorem localIdealProperties (hu : ℵ₀ < κ)
    (hnull : ∀ f : κ.ord.toType → subsets S.ops S.carrier_mem,
      graph (vertex κ) (fun x => subsetCode (vertex κ) (f x).1) ∈ W →
      subsetCode (vertex κ) {x | f x ∈ S.ideal} ∈ W) :
    LocalIdealProperties (vertex κ) W S.ideal :=
  ⟨fun a ⟨b,hb⟩ => S.bounded_null a b hb,
    fun a h => S.club_compl_null a h (Ordinal.toType_nonempty_iff_ne_zero.2 (mt Cardinal.ord_eq_zero.1 (aleph0_pos.trans hu).ne')),
    S.countable_union_null hu,S.diagonal_null,hnull⟩

/-- Lemma 5.4 after closure of the model and of the tail forcing in the ambient
extension. The dense family is defined by the actual values b_A. -/
theorem closedDense {μ : Cardinal.{u}} (hμ : μ ≤ κ) (hW : ClosedSequences W μ) (hsep : Separative Q)
    (hQ : ClosedBelow μ (univ : Set Q)) (hrep : ∀ q : Q, ∃ a, S.seedValue a = iota q) :
    let D := {a : subsets S.ops S.carrier_mem | a ∉ S.ideal ∧ S.seedValue a ∈ range (iota (P := Q))}
    (∀ a : subsets S.ops S.carrier_mem, a ∉ S.ideal → ∃ d ∈ D, d ≤ a) ∧ ClosedBelow μ D := by
  let E := range (iota (P := Q))
  have he : ClosedBelow μ E := by
    intro δ hδ hd f hanti hf
    choose q hq using hf
    have ha : Antitone q := fun a b hab => (iota_le_iota_iff hsep _ _).1 (by rw [hq,hq]; exact hanti hab)
    obtain ⟨q₀,_,hq₀⟩ := hQ δ hδ hd q ha (fun _ => trivial)
    exact ⟨iota q₀,⟨_,rfl⟩,fun i => hq i ▸ (iota_le_iota_iff hsep _ _).2 (hq₀ i)⟩
  apply closedDense_of_closedSequences S.ops.toSetOperations ordinalValue_injective S.carrier_mem
    hW S.ideal (S.completeOnSequences hμ) S.quotientEmbedding (map_bot S.hom) E
  · rintro _ ⟨q,rfl⟩; exact iota_ne_bot q
  · intro b hb
    obtain ⟨q,hq⟩ := iota_dense b hb
    exact ⟨iota q,⟨q,rfl⟩,hq⟩
  · exact he
  · rintro _ ⟨q,rfl⟩
    obtain ⟨a,ha⟩ := hrep q
    exact ⟨IdealQuotient.mk S.ideal a,ha⟩

/-- Lemma 5.5 for the seed ideal of Lemma 5.3, using the dense family of Lemma 5.4. -/
theorem extraction {μ : Cardinal.{u}} (hreg : κ.IsRegular) (hμ : ℵ₀ < μ) (hκ : μ ≤ κ)
    (hW : ClosedSequences W μ) (hsep : Separative Q) (hQ : ClosedBelow μ (univ : Set Q))
    (hrep : ∀ q : Q, ∃ a, S.seedValue a = iota q)
    (hnull : ∀ f : κ.ord.toType → subsets S.ops S.carrier_mem,
      graph (vertex κ) (fun x => subsetCode (vertex κ) (f x).1) ∈ W →
      subsetCode (vertex κ) {x | f x ∈ S.ideal} ∈ W)
    (B : Coding W (vertex κ)) (c : PairColoring κ.ord.toType)
    (hc : Coding.coloringGraph (vertex κ) c ∈ W) :
    ∃ (i : ℕ) (X : subsets S.ops S.carrier_mem), X ∉ S.ideal ∧
      ∀ F : Finset κ.ord.toType, ↑F ⊆ X.1 →
        ∃ Y : subsets S.ops S.carrier_mem, Y.1 = gamma c i X.1 F ∧ Y ∉ S.ideal := by
  letI := S.proper
  have hu := hμ.trans_le hκ
  obtain ⟨hd,hcl⟩ := S.closedDense hκ hW hsep hQ hrep
  apply extraction_for_internal_sets hreg hu S.ops S.carrier_mem (closedOmega_of_closedSequences hμ hW)
    B S.ideal (S.localIdealProperties hu hnull) _ c hc
  refine ⟨_,⟨fun _ h => h.1,hd,?_⟩⟩
  intro f hf hanti
  let e := omegaIso.{u}
  have hpos : 0 < omegaType.{u} :=
    lt_of_le_of_ne bot_le (Ordinal.type_ne_zero_iff_nonempty.2 inferInstance).symm
  obtain ⟨d,hd,hle⟩ := hcl omegaType hpos (omegaType_lt hμ) (fun x => f (e x).down)
    (fun _ _ h => (antitone_nat_of_succ_le hanti) (e.monotone h)) (fun x => hf _)
  exact ⟨d,hd,fun n => by simpa using hle (e.symm (ULift.up n))⟩

end SeedSystem
end
end Forcing
