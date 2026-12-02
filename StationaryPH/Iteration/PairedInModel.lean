import StationaryPH.Iteration.PairedRepresentation

namespace Threading.Material
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {K A : Type u} [LinearOrder K] [WellFoundedLT K] [AddCommGroup A] (c : A ↪ ZFSet.{u}) {M : Set ZFSet.{u}}
private abbrev w := Approx.code (entryCoding (K := K) c)
private abbrev o := ordinalValue (K := K)
private abbrev H (K : Type u) [LinearOrder K] [WellFoundedLT K] := ZFSet.range (ordinalValue (K := K))
abbrev oldPairCode (p : OldPair K A) := prodCode (w c) (w c) p.1

abbrev OldPairs {I : Type u} (g : I → Approx K A) :=
  {z : I × I // g z.2 ≤ g z.1 ∧ (g z.1).height < (g z.2).height}

def oldPairOf {I : Type u} (g : I → Approx K A) (i : OldPairs g) : OldPair K A :=
  ⟨(g i.1.1,g i.1.2),i.2⟩

theorem oldPairs_mem {I : Type u} (g : I → Approx K A) (W : ZFCMinus M)
    (rc : ZFSet.range (w c ∘ g) ∈ M) (hK : H K ∈ M) :
    ZFSet.range (oldPairCode c ∘ oldPairOf g) ∈ M := by
  let ρ : Bool → M := Bool.rec ⟨_,W.empty_mem⟩ ⟨_,hK⟩
  let φ : Fml (Fin 2 ⊕ Bool) := isSubset (.inl 0) (.inl 1) ⊓ exIn (.inr true) fun i a =>
    hasEdge (i (.inl 1)) (i (.inr false)) a ⊓ (hasEdge (i (.inl 0)) (i (.inr false)) a).not
  apply W.relation_mem (w c ∘ g) (w c ∘ g) rc rc (fun a b => g b ≤ g a ∧ (g a).height < (g b).height) φ ρ
  intro p s
  simp only [φ,realize_isSubset W.transitive,Language.Formula.realize_inf,Language.Formula.realize_not,
    realize_exIn W.transitive,realize_hasEdge W.transitive,extend,Sum.elim_inl,Sum.elim_inr,exists_prop]
  change (w c (g p) ⊆ w c (g s) ∧ ∃ a ∈ H K, (ZFSet.pair ∅ a ∈ w c (g s) ∧ ZFSet.pair ∅ a ∉ w c (g p))) ↔ _
  rw [Approx.code_subset]
  have test (p : Approx K A) (i : K) : ZFSet.pair ∅ (o i) ∈ w c p ↔ i < p.height :=
    val_mem_subsetCode (entryCoding c).injective (a := Sum.inl i)
  exact and_congr_right fun _ => ⟨fun ⟨a,ha,hs,hp⟩ => by obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 ha; exact (le_of_not_gt (fun h => hp ((test (g p) i).2 h))).trans_lt ((test (g s) i).1 hs),
    fun h => ⟨_,ZFSet.mem_range.2 ⟨(g p).height,rfl⟩,(test (g s) _).2 h,fun h => lt_irrefl _ ((test (g p) _).1 h)⟩⟩

omit [AddCommGroup A] in
private theorem topEntry_range (W : ZFCMinus M) (hK : H K ∈ M) (coeff : ZFSet.range c ∈ M) : ZFSet.range (entryAtTop (K := K) c) ∈ M := by
  let f := prodCode (o (K := K)) (prodCode (o (K := K)) c)
  have src : ZFSet.range f ∈ M := by rw [range_prodCode,range_prodCode]; exact W.prod_mem hK (W.prod_mem hK coeff)
  have t := Term.pair ((Term.input (W := M) (v := f)).first.pair (.param hK)) Term.input.second
  exact W.termImage_mem src (by simpa only [f,prodCode,firstCoord_pair,secondCoord_pair,entryAtTop,tag] using t)

private theorem incidence {I : Type u} (e : I ↪ OldPair K A) (W : ZFCMinus M) (hD : ZFSet.range (oldPairCode c ∘ e) ∈ M) (hU : ZFSet.range (entryAtTop (K := K) c) ∈ M) :
    subsetCode (prodCode (oldPairCode c ∘ e) (entryAtTop c)) {i : I × (K × K × A) | topEntries c (e i.1) i.2} ∈ M := by
  let f := prodCode (oldPairCode c ∘ e) (entryAtTop (K := K) c)
  let op := W.separationReplacement
  have src : ZFSet.range f ∈ M := by rw [range_prodCode]; exact W.prod_mem hD hU
  let t := Term.input (W := M) (v := f)
  let a := t.second.first.first
  let h₀ := t.first.first.fiber (.param W.empty_mem)
  let h₁ := t.first.second.fiber (.param W.empty_mem)
  have hs := op.sep_mem src a (h₀.insert h₀)
  have ht := op.sep_mem src ((a.pair h₁).pair t.second.second) t.first.second
  let S := {i : I × (K × K × A) | i.2.1 ≤ (e i.1).1.1.height}
  let U := {i : I × (K × K × A) | tag (o i.2.1) (o (e i.1).1.2.height) (o i.2.2.1) (c i.2.2.2) ∈ w c (e i.1).1.2}
  have upper (i j : K) : o i ∈ insert (o j) (o j) ↔ i ≤ j := by
    rw [ZFSet.mem_insert_iff,ordinalValue_mem,ordinalValue_injective.eq_iff]
    exact ⟨fun h => h.elim Eq.le le_of_lt,fun h => (lt_or_eq_of_le h).symm⟩
  have sm : subsetCode f S ∈ M := by
    simpa only [f,Function.comp_apply,oldPairCode,prodCode,entryAtTop,tag,firstCoord_pair,secondCoord_pair,code_height,upper,S] using hs
  have um : subsetCode f U ∈ M := by
    simpa only [f,Function.comp_apply,oldPairCode,prodCode,entryAtTop,tag,firstCoord_pair,secondCoord_pair,code_height,U] using ht
  have oldInj : Function.Injective (oldPairCode c ∘ e) := (prodCode_injective (Approx.code_injective _) (Approx.code_injective _)).comp (Subtype.val_injective.comp e.injective)
  have entryInj : Function.Injective (entryAtTop (K := K) c) := by
    rintro ⟨a,x,y⟩ ⟨b,z,t⟩ h
    obtain ⟨h₁,h₂⟩ := ZFSet.pair_inj.1 h
    obtain rfl := ordinalValue_injective (ZFSet.pair_inj.1 h₁).1
    obtain rfl := ordinalValue_injective (ZFSet.pair_inj.1 h₂).1
    obtain rfl := c.injective (ZFSet.pair_inj.1 h₂).2
    rfl
  have eq : subsetCode f {i | topEntries c (e i.1) i.2} = subsetCode f S ∩ subsetCode f U := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_inter,mem_subsetCode]
    constructor
    · rintro ⟨i,⟨hi,hu⟩,rfl⟩; exact ⟨mem_subsetCode.2 ⟨i,hi,rfl⟩,mem_subsetCode.2 ⟨i,hu,rfl⟩⟩
    · rintro ⟨hs,hu⟩; obtain ⟨i,hi,rfl⟩ := mem_subsetCode.1 hs
      exact ⟨i,⟨hi,(val_mem_subsetCode (prodCode_injective oldInj entryInj)).1 hu⟩,rfl⟩
  exact eq ▸ inter_mem_model op sm um

/-- The bounded pairs represented by a material family of pairs of approximations form a material set. -/
theorem boundedPairs_mem {I : Type u} (e : I ↪ OldPair K A) (W : ZFCMinus M) (hK : H K ∈ M)
    (coeff : ZFSet.range c ∈ M) (hD : ZFSet.range (oldPairCode c ∘ e) ∈ M) :
    ZFSet.range (fun i => pairedCode c (boundedPair (e i))) ∈ M := by
  have U := topEntry_range c W hK coeff
  let b := oldPairCode c ∘ e
  let g := subsetCode (prodCode b (entryAtTop c)) {i | topEntries c (e i.1) i.2}
  have hg : g ∈ M := incidence c e W hD U
  have oldInj : Function.Injective b := (prodCode_injective (Approx.code_injective _) (Approx.code_injective _)).comp (Subtype.val_injective.comp e.injective)
  have sec (i : I) : sectionAt g (b i) = threadRows c (boundedPair (e i)).rows := by
    rw [← topEntries_eq c (e i)]; apply ZFSet.ext; intro z; rw [mem_sectionAt,mem_subsetCode,mem_subsetCode]
    constructor
    · rintro ⟨⟨s,j⟩,h,he⟩; obtain ⟨ha,hb⟩ := ZFSet.pair_inj.1 he; obtain rfl := oldInj ha; exact ⟨j,h,hb⟩
    · rintro ⟨j,hj,rfl⟩; exact ⟨(i,j),hj,rfl⟩
  have im := W.termImage_mem hD ((Term.input (W := M) (v := b)).first.pair (.fiber (.param hg) .input))
  change ZFSet.range (fun i => ZFSet.pair (firstCoord (b i)) (sectionAt g (b i))) ∈ M at im
  simp only [sec] at im
  simpa only [b,Function.comp_apply,oldPairCode,prodCode,firstCoord_pair,pairedCode,boundedPair] using im

/-- D is in every transitive model containing R, κ and the coefficient set.
Each bounded thread is the last row of an end extension in R. -/
theorem paired_range_mem [NoMaxOrder K] (W : ZFCMinus M) (hK : H K ∈ M) (coeff : ZFSet.range c ∈ M)
    (rc : ZFSet.range (w (K := K) c) ∈ M) : ZFSet.range (pairedCode (K := K) c) ∈ M := by
  have D : ZFSet.range (oldPairCode (K := K) c) ∈ M := oldPairs_mem c id W rc hK
  have out := boundedPairs_mem c (Function.Embedding.refl (OldPair K A)) W hK coeff D
  convert out using 1
  apply ZFSet.ext; intro z; rw [ZFSet.mem_range,ZFSet.mem_range]
  exact ⟨fun ⟨p,he⟩ => by obtain ⟨i,rfl⟩ := boundedPair_onto p; exact ⟨i,he⟩,
    fun ⟨i,he⟩ => ⟨boundedPair i,he⟩⟩

end
end Threading.Material
