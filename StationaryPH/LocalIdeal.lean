import StationaryPH.QuotientIdeal
import StationaryPH.Stationary
import StationaryPH.Extraction.Frequent
import StationaryPH.Extraction.Good
import Mathlib.Data.Finset.Max

namespace Extraction

open Set Cardinal
universe u
variable {K : Type u} {A : BooleanSubalgebra (Set K)}

/-- The ideal generated on all subsets by the null members of a Boolean subalgebra.
An internal set is in the generated ideal exactly when it was in the original ideal. -/
def coverIdeal (I : Order.Ideal A) [I.IsProper] : Ideal K where
  Null S := ∃ a : A, a ∈ I ∧ S ⊆ a.1
  empty := ⟨⊥, I.bot_mem, empty_subset _⟩
  subset h := fun ⟨a, ha, h'⟩ => ⟨a, ha, h.trans h'⟩
  union := by
    rintro _ _ ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    exact ⟨a ⊔ b, I.sup_mem ha hb, union_subset_union h h'⟩
  proper := by
    rintro ⟨a, ha, hall⟩
    apply Order.Ideal.IsProper.ne_univ (I := I)
    exact eq_univ_of_forall fun b => I.lower (fun x _ => hall (mem_univ x)) ha

theorem coverIdeal_null_iff (I : Order.Ideal A) [I.IsProper] (a : A) :
    (coverIdeal I).Null a.1 ↔ a ∈ I :=
  ⟨fun ⟨_, h, hsub⟩ => I.lower hsub h, fun h => ⟨a, h, Subset.rfl⟩⟩

/-- External countable completeness on the algebra follows from internal countable
completeness and closure of the model under countable sequences. -/
structure CountablyCompleteOn (I : Order.Ideal A) : Prop where
  union_mem : ∀ f : ℕ → A, (⋃ n, (f n).1) ∈ A
  null_union : ∀ f : ℕ → A, (∀ n, f n ∈ I) → (⟨⋃ n, (f n).1, union_mem f⟩ : A) ∈ I

theorem CountablyCompleteOn.cover {I : Order.Ideal A} [I.IsProper] (hc : CountablyCompleteOn I) :
    (coverIdeal I).CountablyComplete := by
  intro g hg
  choose f hf hf' using hg
  exact ⟨⟨_, hc.union_mem f⟩, hc.null_union f hf, iUnion_mono hf'⟩

/-- The operations on subsets of κ given by internal functions, a pairing function,
a coding of finite sets, and Separation with bounded quantifiers. -/
structure InternalCodes (K : Type u) [LinearOrder K] (A : BooleanSubalgebra (Set K)) where
  pair : K × K ≃ K
  q : Finset K ≃ K
  functions : Set (K → K)
  identity : id ∈ functions
  const : ∀ x : K, (fun _ => x) ∈ functions
  comp : ∀ {f g}, f ∈ functions → g ∈ functions → f ∘ g ∈ functions
  left : (fun x => (pair.symm x).1) ∈ functions
  right : (fun x => (pair.symm x).2) ∈ functions
  pairing : ∀ {f g}, f ∈ functions → g ∈ functions → (fun x => pair (f x, g x)) ∈ functions
  insertion : (fun w => q (insert (pair.symm w).2 (q.symm (pair.symm w).1))) ∈ functions
  preimage_mem : ∀ {f S}, f ∈ functions → S ∈ A → f ⁻¹' S ∈ A
  exists_mem : ∀ {S : Set K}, S ∈ A → {x | ∃ y, pair (x,y) ∈ S} ∈ A
  lt_mem : {w | (pair.symm w).1 < (pair.symm w).2} ∈ A
  fin_mem : {w | (pair.symm w).2 ∈ q.symm (pair.symm w).1} ∈ A

namespace InternalCodes
variable [LinearOrder K] (W : InternalCodes K A)

/-- The code of a κ-sequence of subsets of κ. -/
def relation (r : K → K → Prop) : Set K := {w | r (W.pair.symm w).1 (W.pair.symm w).2}

@[simp] theorem mem_relation (r : K → K → Prop) (a b : K) :
    W.pair (a,b) ∈ W.relation r ↔ r a b := by simp [relation]

theorem subst {r : K → K → Prop} (hr : W.relation r ∈ A) {f g : K → K}
    (hf : f ∈ W.functions) (hg : g ∈ W.functions) : {w | r (f w) (g w)} ∈ A := by
  have he : {w | r (f w) (g w)} = (fun w => W.pair (f w, g w)) ⁻¹' W.relation r := by
    ext w; simp
  rw [he]
  exact W.preimage_mem (W.pairing hf hg) hr

theorem forall_mem {r : K → K → Prop} (hr : W.relation r ∈ A) : {x | ∀ y, r x y} ∈ A := by
  classical
  have h := A.compl_mem (W.exists_mem (A.compl_mem hr))
  simpa only [mem_compl_iff, mem_relation, compl_setOf, not_exists, not_not] using h

/-- The relation `F ⊆ d` for finite sets coded by `q`. -/
theorem below_mem : W.relation (fun a d => ∀ x ∈ W.q.symm a, x < d) ∈ A := by
  let l := fun x => (W.pair.symm x).1
  let s := fun x => (W.pair.symm x).2
  apply W.forall_mem (r := fun w x => x ∈ W.q.symm (l w) → x < s w)
  have h₁ := W.subst (r := fun a x => x ∈ W.q.symm a) W.fin_mem (W.comp W.left W.left) W.right
  have h₂ := W.subst (r := fun x y => x < y) W.lt_mem W.right (W.comp W.right W.left)
  have h := A.sup_mem (A.compl_mem h₁) h₂
  convert h using 1
  ext w
  simp only [relation, mem_setOf_eq, Set.sup_eq_union, mem_union, mem_compl_iff, Function.comp_apply]
  exact imp_iff_not_or

/-- The set of points below which all codes of finite subsets remain. -/
def C := {d : K | ∀ F : Finset K, (∀ x ∈ F, x < d) → W.q F < d}

theorem C_mem : W.C ∈ A := by
  have h₁ := W.subst W.below_mem W.right W.left
  have h₂ := W.subst (r := fun x y => x < y) W.lt_mem W.right W.left
  have hrel : W.relation (fun d a => (∀ x ∈ W.q.symm a, x < d) → a < d) ∈ A := by
    convert A.sup_mem (A.compl_mem h₁) h₂ using 1
    ext w
    exact imp_iff_not_or
  have he : W.C = {d | ∀ a : K, (∀ x ∈ W.q.symm a, x < d) → a < d} := by
    ext d
    exact ⟨fun h a ha => by simpa using h (W.q.symm a) ha,
      fun h F hF => h (W.q F) (by simpa using hF)⟩
  rw [he]
  exact W.forall_mem hrel


/-- The code of the family of finite common neighborhoods is internal whenever
the edge relation and the set of vertices are internal. -/
theorem gamma_mem {c : PairColoring K} {i : ℕ}
    (hedge : W.relation (fun x y => y ∈ neighbors c i x) ∈ A)
    {B : Set K} (hB : B ∈ A) :
    W.relation (fun a y => y ∈ gamma c i B (W.q.symm a)) ∈ A := by
  let l := fun x => (W.pair.symm x).1
  let s := fun x => (W.pair.symm x).2
  have h₁ := W.subst (r := fun a x => x ∈ W.q.symm a) W.fin_mem (W.comp W.left W.left) W.right
  have h₂ := W.subst hedge W.right (W.comp W.right W.left)
  have hrel : W.relation (fun w x => x ∈ W.q.symm (l w) → s w ∈ neighbors c i x) ∈ A := by
    convert A.sup_mem (A.compl_mem h₁) h₂ using 1
    ext w
    exact imp_iff_not_or
  exact A.inf_mem (W.preimage_mem W.right hB) (W.forall_mem hrel)

end InternalCodes

theorem isClub_finiteCodes {κ : Cardinal.{u}} {A : BooleanSubalgebra (Set κ.ord.toType)}
    (W : InternalCodes κ.ord.toType A) (hκ : κ.IsRegular) (hu : ℵ₀ < κ) : IsClub W.C :=
  isClub_finiteClosurePoints hκ hu W.q

private theorem iUnion_internal {I : Order.Ideal A} (hc : CountablyCompleteOn I)
    (f : ℕ → Set K) (hm : ∀ n, f n ∈ A) : (⋃ n, f n) ∈ A :=
  hc.union_mem (fun n => ⟨f n, hm n⟩)

private theorem iInter_internal {I : Order.Ideal A} (hc : CountablyCompleteOn I)
    (f : ℕ → Set K) (hm : ∀ n, f n ∈ A) : (⋂ n, f n) ∈ A := by
  simpa only [compl_iUnion, compl_compl] using
    A.compl_mem (iUnion_internal hc (fun n => (f n)ᶜ) (fun n => A.compl_mem (hm n)))

/-- For an internal sequence of subsets, the set of null indices is internal. -/
def NullIndices [LinearOrder K] (W : InternalCodes K A) (I : Ideal K) :=
  ∀ r : K → K → Prop, W.relation r ∈ A → {x | I.Null {y | r x y}} ∈ A

/-- Normality for internal sequences of null sets. -/
def InternallyNormal [LinearOrder K] (W : InternalCodes K A) (I : Ideal K) :=
  ∀ r : K → K → Prop, W.relation r ∈ A → (∀ x, I.Null {y | r x y}) →
    I.Null {y | ∃ x < y, r x y}

/-- The local ideal argument in Lemma 5.5 on the algebra of internal subsets.
All tests for frequency and all applications of normality are internal. -/
theorem extraction_on_subalgebra {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hu : ℵ₀ < κ)
    {A : BooleanSubalgebra (Set κ.ord.toType)} (W : InternalCodes κ.ord.toType A)
    (I : Order.Ideal A) [I.IsProper] (hc : CountablyCompleteOn I)
    (hN : NullIndices W (coverIdeal I)) (hn : InternallyNormal W (coverIdeal I))
    (hs : ∀ x : κ.ord.toType, (coverIdeal I).Null {x})
    (hclub : ∀ C ∈ A, IsClub C → (coverIdeal I).Null Cᶜ)
    (hd : ∃ 𝒟, DenseOn (fun S => S ∈ A ∧ (coverIdeal I).Pos S) 𝒟)
    (c : PairColoring κ.ord.toType) (hcW : ∀ i, W.relation (fun x y => y ∈ neighbors c i x) ∈ A) :
    ∃ (i : ℕ) (X : A), X ∉ I ∧ ∀ F : Finset κ.ord.toType, ↑F ⊆ X.1 →
      ∃ Y : A, Y.1 = gamma c i X.1 F ∧ Y ∉ I := by
  classical
  let J := coverIdeal I
  let P (S : Set κ.ord.toType) := S ∈ A ∧ J.Pos S
  have hex (n : ℕ) (B D : Set κ.ord.toType) (hB : P B) (hD : P D) :
      {z | z ∈ B ∧ J.Null (neighbors c n z ∩ D)} ∈ A := by
    apply A.inf_mem hB.1
    exact hN (fun x y => y ∈ neighbors c n x ∩ D)
      (A.inf_mem (hcW n) (W.preimage_mem W.right hD.1))
  obtain ⟨i, B, hp, hf⟩ := exists_frequentSeqOn J P c hc.cover hs (fun h => h.2)
    ⟨A.top_mem, J.proper⟩ (fun n S D hS hD he => ⟨hex n S D hS hD, he⟩) hd
  let U := ⋃ n, B n
  have hU : U ∈ A := iUnion_internal hc B fun n => (hp n).1
  have hγ (Y : Set κ.ord.toType) (hY : Y ∈ A) (F : Finset κ.ord.toType) :
      gamma c i Y F ∈ A := by
    simpa using W.subst (W.gamma_mem (hcW i) hY) (W.const (W.q F)) W.identity
  let H := {a | Good J c i B (W.q.symm a)}
  have hH : H ∈ A := by
    let S (n : ℕ) := {a | J.Pos (gamma c i (B n) (W.q.symm a))}
    have hS (n : ℕ) : S n ∈ A :=
      A.compl_mem (hN _ (W.gamma_mem (hcW i) (hp n).1))
    let T (m n : ℕ) : Set κ.ord.toType := if m ≤ n then S n else univ
    have hT (m n : ℕ) : T m n ∈ A := by
      dsimp only [T]; split
      · exact hS _
      · exact A.top_mem
    have he : H = ⋃ m, ⋂ n, T m n := by
      ext a
      simp only [H, Good, S, T, mem_setOf_eq, mem_iUnion, mem_iInter]
      constructor
      · rintro ⟨m, hm⟩; exact ⟨m, fun n => by split <;> simp_all [S]⟩
      · rintro ⟨m, hm⟩
        exact ⟨m, fun n hn => by simpa [hn, S] using hm n⟩
    rw [he]
    exact iUnion_internal hc _ (fun m => iInter_internal hc _ (hT m))
  let R (a z : κ.ord.toType) := z ∈ exceptional J c i B (W.q.symm a)
  have hR : W.relation R ∈ A := by
    have h := A.inf_mem (W.preimage_mem W.right hU)
      (A.inf_mem (W.preimage_mem W.left hH) (A.compl_mem (W.preimage_mem W.insertion hH)))
    convert h using 1
    ext w
    change _ ↔ _ ∧ _ ∧ ¬ Good J c i B (W.q.symm (W.q _))
    rw [W.q.symm_apply_apply]
    simp only [InternalCodes.relation, R, exceptional, U, H, mem_setOf_eq, mem_preimage]
    congr! 7
  have hE (a : κ.ord.toType) : J.Null {z | R a z} :=
    exceptional_null_of_frequency hc.cover _ fun n m hnm hpos =>
      hf n m hnm _ ⟨hγ _ (hp m).1 _, hpos⟩ (fun _ hz => hz.1)
  let Z := {y | ∃ x < y, R x y}
  have hZ : J.Null Z := hn R hR hE
  have hZW : Z ∈ A := by
    have hS := W.subst hR W.right W.left
    have hlt := W.subst (r := fun x y => x < y) W.lt_mem W.right W.left
    simpa only [Z, Set.inf_eq_inter, mem_inter_iff, mem_setOf_eq, W.pair.symm_apply_apply] using
      W.exists_mem (A.inf_mem hlt hS)
  let X : A := ⟨(U ∩ W.C) \ Z, A.sdiff_mem (A.inf_mem hU W.C_mem) hZW⟩
  have hUX : J.Null (U \ X.1) := by
    apply J.subset _ (J.union (hclub W.C W.C_mem (isClub_finiteCodes W hκ hu)) hZ)
    intro x hx
    by_cases h : x ∈ W.C
    · exact Or.inr (Classical.byContradiction (fun h' => hx.2 ⟨⟨hx.1,h⟩,h'⟩))
    · exact Or.inl h
  have hg (F : Finset κ.ord.toType) : ↑F ⊆ X.1 → Good J c i B F := by
    induction F using Finset.induction_on_max with
    | h0 => exact fun _ => ⟨0, fun m _ => by simpa using (hp m).2⟩
    | step z F hlt ih =>
      intro h
      have hz := h (Finset.mem_insert_self z F)
      have hF := ih (fun _ hy => h (Finset.mem_insert_of_mem hy))
      by_contra hbad
      apply hz.2
      refine ⟨W.q F, hz.1.2 F hlt, ?_⟩
      dsimp only [R]; rw [W.q.symm_apply_apply]
      refine ⟨hz.1.1, hF, ?_⟩
      convert hbad using 1
      congr! 3
  have hpos (F : Finset κ.ord.toType) (hF : ↑F ⊆ X.1) : J.Pos (gamma c i X.1 F) := by
    obtain ⟨m, hm⟩ := hg F hF
    intro hn
    apply hm m le_rfl
    apply J.subset _ (J.union hn hUX)
    intro z hz
    by_cases hx : z ∈ X.1
    · exact Or.inl ⟨hx,hz.2⟩
    · exact Or.inr ⟨mem_iUnion.mpr ⟨m,hz.1⟩,hx⟩
  have hX : J.Pos X.1 := by simpa using hpos ∅ (by simp)
  exact ⟨i, X, fun h => hX ((coverIdeal_null_iff I X).2 h), fun F hF =>
    ⟨⟨_, hγ _ X.2 F⟩, rfl, fun h => hpos F hF ((coverIdeal_null_iff I _).2 h)⟩⟩

end Extraction
