import StationaryPH.Levy.ChainCondition
import StationaryPH.Descent.Distributive
import StationaryPH.Forcing.BooleanWitness

namespace Forcing.SetFormula
open Set Cardinal FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {κ : Cardinal.{u}} {P : Type u} [Preorder P] {J : Type u}

/-- A single ground ordinal bounds all the possible decisions at fewer than κ indices. -/
theorem bound_decisions_of_chainCondition (hκ : κ.IsRegular) (hJ : #J < κ)
    (cc : ∀ A : Set P, IsAntichain (fun p q => ∃ r, r ≤ p ∧ r ≤ q) A → #A < κ)
    (D : J → κ.ord.toType → P → Prop)
    (unique : ∀ i x y p q, D i x p → D i y q → (∃ r, r ≤ p ∧ r ≤ q) → x = y) :
    ∃ b : κ.ord.toType, ∀ i y p, D i y p → y < b := by
  let S (i : J) := {y : κ.ord.toType | ∃ p, D i y p}
  have small (i : J) : #(S i) < κ := by
    let p (y : S i) := y.2.choose
    have h (y : S i) : D i y.1 (p y) := y.2.choose_spec
    have eq (x y : S i) (hc : ∃ r, r ≤ p x ∧ r ≤ p y) : x = y :=
      Subtype.ext (unique i _ _ _ _ (h x) (h y) hc)
    have inj : Function.Injective p := fun x y he => eq x y ⟨p x,le_rfl,he.le⟩
    rw [← mk_range_eq p inj]
    apply cc
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hne hc
    exact hne (congrArg p (eq x y hc))
  choose a ha using fun i => Levy.upperBound hκ (small i) (fun y : S i => y.1)
  obtain ⟨b,hb⟩ := Levy.upperBound hκ hJ a
  exact ⟨b,fun i y p hy => (ha i ⟨y,p,hy⟩).trans (hb i)⟩

/-- The values of g on d which are in k are cofinal in k. -/
def cofinalValuesF : Fml (Fin 3) := allIn 2 fun a x =>
  exIn (a 1) fun b i => exIn (b (a 2)) fun e y =>
    ((isValue (0 : Fin 3) 1 2).relabel ![y,e (b (a 0)),e i]) ⊓ (isMem y (e (b x))).not

theorem realize_cofinalValuesF {W : Set ZFSet.{u}} (hW : Transitive W) (ρ : Fin 3 → W) :
    cofinalValuesF.Realize ρ ↔ ∀ x ∈ (ρ 2).1, ∃ i ∈ (ρ 1).1,
      valueAt (ρ 0).1 i ∈ (ρ 2).1 ∧ valueAt (ρ 0).1 i ∉ x := by
  simp only [cofinalValuesF,realize_allIn hW,realize_exIn hW,Language.Formula.realize_inf,
    Language.Formula.realize_relabel,realize_isValue hW,Language.Formula.realize_not,realize_isMem,
    extend,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  constructor
  · intro H x hx
    obtain ⟨i,hi,y,hy,he,hn⟩ := H x hx
    change y = valueAt (ρ 0).1 i at he
    exact ⟨i,hi,he ▸ hy,he ▸ hn⟩
  · intro H x hx
    obtain ⟨i,hi,hy,hn⟩ := H x hx
    exact ⟨i,hi,_,hy,rfl,hn⟩

variable [OrderTop P] {T : Set (Name P)} {α : Type}

private theorem checked_exIn (v : J → ZFSet.{u}) (cv : J → T) (hv : ∀ i, (cv i).1 = check (v i))
    (d : α) (ψ : Body α) (ρ : α → T) (hd : (ρ d).1 = check (ZFSet.range v)) {p : P}
    (H : Holds T (exIn d ψ) ρ p) : ∃ q ≤ p, ∃ i, Holds T (ψ Sum.inl (.inr ())) (addArg ρ (cv i)) q := by
  obtain ⟨s,hs,t,ht,h⟩ := (holds_exIn _ _ ρ p).1 H p le_rfl
  rw [hd] at ht
  obtain ⟨q,hq,y,hy,heq⟩ := Name.dense_check_eq ht s le_rfl
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hy
  refine ⟨q,hq.trans hs,i,(forces_congr _ (addArg ρ t) (addArg ρ (cv i)) Fin.elim0 Fin.elim0 q ?_ (fun j => j.elim0)).1
    (forces_mono _ _ _ _ hq h)⟩
  rintro (j|⟨⟩)
  · exact Name.forcesEq_refl _ _
  · change t.1.ForcesEq (cv i).1 q
    rwa [hv]

private abbrev Value (g i y : T) (p : P) := Holds T (isValue (0 : Fin 3) 1 2) ![y,g,i] p

omit [OrderTop P] in
private theorem value_mem (g i y z : T) {p q : P} (h : Value g i y p) (hq : q ≤ p) :
    z.1.ForcesMem y.1 q ↔ Holds T (memEval (0 : Fin 3) 1 2) ![z,g,i] q := by
  let env := addArg ![y,g,i] z
  let f : Fin 3 → Fin 3 ⊕ Unit := ![.inr (),.inl 1,.inl 2]
  have rel := holds_relabel (memEval (0 : Fin 3) 1 2) f env q
  have he : env ∘ f = ![z,g,i] := by funext j; fin_cases j <;> rfl
  rw [he] at rel
  have H := (holds_allSets _ ![y,g,i] p).1 h z
  have hr := (holds_inf _ _ env p).1 H
  exact ⟨fun hm => rel.1 (hr.1 q hq hm),fun hv => hr.2 q hq (rel.2 hv)⟩

private theorem checked_value_unique (g i : T) (cy : κ.ord.toType → T)
    (hy : ∀ y, (cy y).1 = check (ordinalValue y)) {x y : κ.ord.toType} {p q : P}
    (hx : Value g i (cy x) p) (hq : Value g i (cy y) q) (hc : ∃ r, r ≤ p ∧ r ≤ q) : x = y := by
  obtain ⟨r,hr,hs⟩ := hc
  have small {x y : κ.ord.toType} {p q : P} (hxy : x < y) (hx : Value g i (cy x) p)
      (hh : Value g i (cy y) q) (hr : r ≤ p) (hs : r ≤ q) : False := by
    have eq := (value_mem _ _ _ (cy x) hx hr).trans (value_mem _ _ _ (cy x) hh hs).symm
    rw [hy,hy,Name.forcesMem_check_iff,Name.forcesMem_check_iff,ordinalValue_mem,ordinalValue_mem] at eq
    exact (lt_irrefl x) (eq.2 hxy)
  exact le_antisymm (le_of_not_gt (fun h => small h hq hx hs hr)) (le_of_not_gt (fun h => small h hx hq hr hs))

/-- Below every condition, the values in checked κ of any name on a checked ground set of size < κ are bounded. -/
theorem bound_checked_values (hκ : κ.IsRegular) (hJ : #J < κ)
    (cc : ∀ A : Set P, IsAntichain (fun p q => ∃ r, r ≤ p ∧ r ≤ q) A → #A < κ)
    (g : T) (ci : J → T) (cy : κ.ord.toType → T) (hy : ∀ y, (cy y).1 = check (ordinalValue y)) :
    ∃ b : κ.ord.toType, ∀ i y p, Holds T (isValue (0 : Fin 3) 1 2) ![cy y,g,ci i] p → y < b := by
  apply bound_decisions_of_chainCondition hκ hJ cc
  exact fun i _ _ _ _ => checked_value_unique g (ci i) cy hy

private def DenselyBounded (κ : Cardinal.{u}) (T : Set (Name P)) := ∀ {J : Type u}, #J < κ →
  ∀ (g : T) (ci : J → T) (cy : κ.ord.toType → T), (∀ y, (cy y).1 = check (ordinalValue y)) →
  ∀ p : P, ∃ q ≤ p, ∃ b : κ.ord.toType, ∀ i y r, r ≤ q → Value g (ci i) (cy y) r → y < b

private theorem denselyBounded_of_cc (hκ : κ.IsRegular)
    (cc : ∀ A : Set P, IsAntichain (fun p q => ∃ r, r ≤ p ∧ r ≤ q) A → #A < κ) : DenselyBounded κ T := by
  intro J hJ g ci cy hy p
  obtain ⟨b,hb⟩ := bound_checked_values hκ hJ cc g ci cy hy
  exact ⟨p,le_rfl,b,fun i y r _ => hb i y r⟩

private theorem denselyBounded_of_distributive (hκ : κ.IsRegular) (hP : Descent.Distributive κ P) :
    DenselyBounded κ T := by
  classical
  intro J hJ g ci cy hy p
  let D (i : J) := {q : P | (∃ y, Value g (ci i) (cy y) q) ∨ ∀ r ≤ q, ∀ y, ¬ Value g (ci i) (cy y) r}
  have lower (i : J) : IsLowerSet (D i) := by
    rintro r q hr (⟨y,hm⟩|hn)
    · exact Or.inl ⟨y,forces_mono _ _ _ _ hr hm⟩
    · exact Or.inr fun s hs => hn s (hs.trans hr)
  have dense (i : J) (q : P) : ∃ r ≤ q, r ∈ D i := by
    by_cases h : ∃ r ≤ q, ∃ y, Value g (ci i) (cy y) r
    · obtain ⟨r,hr,y,hy⟩ := h; exact ⟨r,hr,Or.inl ⟨y,hy⟩⟩
    · push_neg at h; exact ⟨q,le_rfl,Or.inr h⟩
  obtain ⟨q,hq,hd⟩ := hP J hJ D lower dense p
  have existsVal (i : J) : ∃ y : κ.ord.toType, ∀ r ≤ q, ∀ z, Value g (ci i) (cy z) r → z = y := by
    rcases hd i with ⟨y,h⟩|hn
    · exact ⟨y,fun r hr z hz => checked_value_unique g (ci i) cy hy hz h ⟨r,le_rfl,hr⟩⟩
    · have ne := Ordinal.toType_nonempty_iff_ne_zero.2 (mt Cardinal.ord_eq_zero.1 (aleph0_pos.trans_le hκ.1).ne')
      exact ⟨Classical.choice ne,fun r hr z hz => (hn r hr z hz).elim⟩
  choose f hf using existsVal
  obtain ⟨b,hb⟩ := Levy.upperBound hκ hJ f
  exact ⟨q,hq,b,fun i z r hr hz => (hf i r hr z hz).trans_lt (hb i)⟩

private theorem not_forces_cofinalValues_of_bound (bound : DenselyBounded κ T) (hJ : #J < κ)
    (v : J → ZFSet.{u}) (ci : J → T) (hi : ∀ i, (ci i).1 = check (v i))
    (cy : κ.ord.toType → T) (hy : ∀ y, (cy y).1 = check (ordinalValue y))
    (g d k : T) (hd : d.1 = check (ZFSet.range v)) (hk : k.1 = check (Levy.ordinalSet κ)) (p : P) :
    ¬ Holds T cofinalValuesF ![g,d,k] p := by
  obtain ⟨q,hq,b,hb⟩ := bound hJ g ci cy hy p
  intro Hp
  have H : Holds T cofinalValuesF ![g,d,k] q := forces_mono T cofinalValuesF ![g,d,k] Fin.elim0 hq Hp
  have hm : (cy b).1.ForcesMem k.1 q := by
    rw [hy,hk,Name.forcesMem_check_iff]; exact ZFSet.mem_range.2 ⟨b,rfl⟩
  let ρ := ![g,d,k]
  rw [cofinalValuesF,allIn,holds_allSets] at H
  have H₁ := H (cy b) q le_rfl hm
  obtain ⟨r,hr,i,H₂⟩ := checked_exIn (α := Fin 3 ⊕ Unit) v ci hi (Sum.inl 1) _ (addArg ρ (cy b)) hd H₁
  obtain ⟨s,hs,y,H₃⟩ := checked_exIn (α := (Fin 3 ⊕ Unit) ⊕ Unit) ordinalValue cy hy (Sum.inl (Sum.inl 2)) _
    (addArg (addArg ρ (cy b)) (ci i)) hk H₂
  let a := addArg (addArg (addArg ρ (cy b)) (ci i)) (cy y)
  have hv := (holds_inf _ _ a s).1 H₃
  have h := (holds_relabel _ _ a s).1 hv.1
  have e : a ∘ ![.inr (),.inl (.inl (.inl (0 : Fin 3))),.inl (.inr ())] = ![cy y,g,ci i] := by
    funext j; fin_cases j <;> rfl
  rw [e] at h
  apply hv.2 s le_rfl
  change (cy y).1.ForcesMem (cy b).1 s
  rw [hy,hy,Name.forcesMem_check_iff,ordinalValue_mem]; exact hb i y s (hs.trans hr) h

/-- No condition forces an unbounded map from a ground set of size < κ into the checked ground ordinal κ. -/
theorem not_forces_cofinalValues (hκ : κ.IsRegular) (hJ : #J < κ)
    (cc : ∀ A : Set P, IsAntichain (fun p q => ∃ r, r ≤ p ∧ r ≤ q) A → #A < κ)
    (v : J → ZFSet.{u}) (ci : J → T) (hi : ∀ i, (ci i).1 = check (v i))
    (cy : κ.ord.toType → T) (hy : ∀ y, (cy y).1 = check (ordinalValue y))
    (g d k : T) (hd : d.1 = check (ZFSet.range v)) (hk : k.1 = check (Levy.ordinalSet κ)) (p : P) :
    ¬ Holds T cofinalValuesF ![g,d,k] p :=
  not_forces_cofinalValues_of_bound (denselyBounded_of_cc hκ cc) hJ v ci hi cy hy g d k hd hk p

/-- Every map from a smaller ordinal has bounded range in the ordinal k. -/
def regularOrdinalF : Fml Unit := allIn () fun a d => allSets fun b g =>
  (cofinalValuesF.relabel ![g,b d,b (a ())]).not

theorem realize_regularOrdinalF {W : Set ZFSet.{u}} (hW : Transitive W) (k : W) :
    regularOrdinalF.Realize (fun _ => k) ↔ ∀ d ∈ k.1, ∀ g : W, ∃ b ∈ k.1,
      ∀ i ∈ d, valueAt g.1 i ∈ k.1 → valueAt g.1 i ∈ b := by
  classical
  simp only [regularOrdinalF,realize_allIn hW,realize_allSets,Language.Formula.realize_not,
    Language.Formula.realize_relabel,realize_cofinalValuesF hW]
  push_neg
  rfl

private theorem forces_regular_of_bound (bound : DenselyBounded κ T)
    (cy : κ.ord.toType → T) (hy : ∀ y, (cy y).1 = check (ordinalValue y))
    (k : T) (hk : k.1 = check (Levy.ordinalSet κ)) (p : P) :
    Holds T regularOrdinalF (fun _ => k) p := by
  rw [regularOrdinalF,allIn,holds_allSets]
  intro d q _ hd
  apply (holds_allSets _ _ q).2
  intro g s hs hco
  have hm : d.1.ForcesMem k.1 s := Name.forcesMem_mono hs hd
  rw [hk] at hm
  obtain ⟨r,hr,z,hz,he⟩ := Name.dense_check_eq hm s le_rfl
  obtain ⟨a,rfl⟩ := ZFSet.mem_range.1 hz
  let v (i : Iio a) := ordinalValue i.1
  have hdom : ZFSet.range v = ordinalValue a := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_range,mem_ordinalValue_iff]
    exact ⟨fun ⟨i,h⟩ => ⟨i.1,i.2,h⟩,fun ⟨i,hi,e⟩ => ⟨⟨i,hi⟩,e⟩⟩
  let f : Fin 3 → (Unit ⊕ Unit) ⊕ Unit := ![.inr (),.inl (.inr ()),.inl (.inl ())]
  let ρ := addArg (addArg (fun _ : Unit => k) d) g
  have rel := (holds_relabel cofinalValuesF f ρ s).1 hco
  have env : ρ ∘ f = ![g,d,k] := by funext j; fin_cases j <;> rfl
  rw [env] at rel
  have hnew := (forces_congr cofinalValuesF ![g,d,k] ![g,cy a,k] Fin.elim0 Fin.elim0 r (by
    intro j; fin_cases j
    · exact Name.forcesEq_refl _ _
    · change d.1.ForcesEq (cy a).1 r; rwa [hy]
    · exact Name.forcesEq_refl _ _) (fun j => j.elim0)).1 (forces_mono _ _ _ _ hr rel)
  exact not_forces_cofinalValues_of_bound bound (mk_Iio_ord_toType a) v (fun i => cy i.1) (fun i => hy i.1)
    cy hy g (cy a) k (by rw [hdom,hy]) hk r hnew

/-- The κ-chain condition forces regularity of the checked ground ordinal κ. -/
theorem forces_regularOrdinal (hκ : κ.IsRegular)
    (cc : ∀ A : Set P, IsAntichain (fun p q => ∃ r, r ≤ p ∧ r ≤ q) A → #A < κ)
    (cy : κ.ord.toType → T) (hy : ∀ y, (cy y).1 = check (ordinalValue y))
    (k : T) (hk : k.1 = check (Levy.ordinalSet κ)) (p : P) :
    Holds T regularOrdinalF (fun _ => k) p :=
  forces_regular_of_bound (denselyBounded_of_cc hκ cc) cy hy k hk p

/-- A <κ-distributive forcing preserves regularity of the checked ground ordinal κ. -/
theorem forces_regularOrdinal_of_distributive (hκ : κ.IsRegular) (hP : Descent.Distributive κ P)
    (cy : κ.ord.toType → T) (hy : ∀ y, (cy y).1 = check (ordinalValue y))
    (k : T) (hk : k.1 = check (Levy.ordinalSet κ)) (p : P) :
    Holds T regularOrdinalF (fun _ => k) p :=
  forces_regular_of_bound (denselyBounded_of_distributive hκ hP) cy hy k hk p

variable {M : Set ZFSet.{u}} {w : P → ZFSet.{u}} {G : Set P}

private theorem extension_bounds_of_bound (bound : DenselyBounded κ (internalNames M w))
    (modM : ZFCMinus M) (m : PosetIn M w) (hw : Function.Injective w) (gen : GenericOver M w G)
    (hk : Levy.ordinalSet κ ∈ M) {d : ZFSet.{u}} (hd : d ∈ Levy.ordinalSet κ) (g : extension M w G) :
    ∃ b ∈ Levy.ordinalSet κ, ∀ i ∈ d, valueAt g.1 i ∈ Levy.ordinalSet κ → valueAt g.1 i ∈ b := by
  let K := m.checkInternal modM ⟨Levy.ordinalSet κ,hk⟩
  let ht := gen.top_mem m
  let k : extension M w G := ⟨Levy.ordinalSet κ,ground_subset_extension modM (m.conditions ⊤) ht hk⟩
  let cy (x : κ.ord.toType) := m.checkInternal modM ⟨ordinalValue x,modM.transitive hk (ZFSet.mem_range.2 ⟨x,rfl⟩)⟩
  have h := forces_regular_of_bound bound cy (fun _ => rfl) K rfl ⊤
  have H := (m.truth_extension modM hw gen regularOrdinalF (fun _ => k) (fun _ => K)
    (fun _ => val_check ht (Levy.ordinalSet κ))).2 ⟨⊤,ht,h⟩
  exact (realize_regularOrdinalF (extension_transitive M w G modM.transitive) k).1 H d hd g

/-- In M[G], the values below the ground ordinal κ of every graph on an ordinal d < κ are bounded in κ. -/
theorem extension_bounds_values (hκ : κ.IsRegular)
    (cc : ∀ A : Set P, IsAntichain (fun p q => ∃ r, r ≤ p ∧ r ≤ q) A → #A < κ)
    (modM : ZFCMinus M) (m : PosetIn M w) (hw : Function.Injective w) (gen : GenericOver M w G)
    (hk : Levy.ordinalSet κ ∈ M) {d : ZFSet.{u}} (hd : d ∈ Levy.ordinalSet κ) (g : extension M w G) :
    ∃ b ∈ Levy.ordinalSet κ, ∀ i ∈ d, valueAt g.1 i ∈ Levy.ordinalSet κ → valueAt g.1 i ∈ b :=
  extension_bounds_of_bound (denselyBounded_of_cc hκ cc) modM m hw gen hk hd g

/-- In a <κ-distributive extension, every graph on an ordinal below the ground ordinal κ has bounded values in κ. -/
theorem extension_bounds_of_distributive (hκ : κ.IsRegular) (hP : Descent.Distributive κ P)
    (modM : ZFCMinus M) (m : PosetIn M w) (hw : Function.Injective w) (gen : GenericOver M w G)
    (hk : Levy.ordinalSet κ ∈ M) {d : ZFSet.{u}} (hd : d ∈ Levy.ordinalSet κ) (g : extension M w G) :
    ∃ b ∈ Levy.ordinalSet κ, ∀ i ∈ d, valueAt g.1 i ∈ Levy.ordinalSet κ → valueAt g.1 i ∈ b :=
  extension_bounds_of_bound (denselyBounded_of_distributive hκ hP) modM m hw gen hk hd g

end
end Forcing.SetFormula

namespace Levy
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {ν κ : Cardinal.{u}} (hν : ν.IsRegular) (hκ : κ.IsInaccessible) (hlt : ν < κ)
include hκ hlt

/-- No condition in Col(ν,<κ) forces any name to be cofinal from δ into κ, for a ground ordinal δ < κ. -/
theorem not_forces_cofinal_ordinal (δ : Ordinal.{u}) (hδ : δ < κ.ord) (g : Name (groundPoset ν κ hν.1).Condition) (p : (groundPoset ν κ hν.1).Condition) :
    ¬ Holds (univ : Set (Name (groundPoset ν κ hν.1).Condition)) cofinalValuesF
      ![⟨g,trivial⟩,⟨check (ZFSet.range (ordinalValue (K := δ.toType))),trivial⟩,⟨check (ordinalSet κ),trivial⟩] p :=
  not_forces_cofinalValues (T := (univ : Set (Name (groundPoset ν κ hν.1).Condition))) hκ.2.1 ((mk_toType δ).trans_lt (lt_ord.1 hδ)) (chainCondition hκ hν hlt)
    ordinalValue (fun i => ⟨check (ordinalValue i),trivial⟩) (fun _ => rfl)
    (fun y => ⟨check (ordinalValue y),trivial⟩) (fun _ => rfl) _ _ _ rfl rfl p

/-- Col(ν,<κ) forces the checked ground ordinal κ to be regular. -/
theorem forces_regular (p : (groundPoset ν κ hν.1).Condition) :
    Holds (univ : Set (Name (groundPoset ν κ hν.1).Condition)) regularOrdinalF
      (fun _ => ⟨check (ordinalSet κ),trivial⟩) p :=
  forces_regularOrdinal (T := (univ : Set (Name (groundPoset ν κ hν.1).Condition)))
    hκ.2.1 (chainCondition hκ hν hlt) (fun y => ⟨check (ordinalValue y),trivial⟩)
    (fun _ => rfl) _ rfl p

/-- The ground ordinal κ remains regular in the Lévy extension. -/
theorem ground_regular_in_extension {M : Set ZFSet.{u}} {w : (groundPoset ν κ hν.1).Condition → ZFSet.{u}} {G : Set (groundPoset ν κ hν.1).Condition}
    (modM : ZFCMinus M) (m : PosetIn M w) (hw : Function.Injective w) (gen : GenericOver M w G)
    (hk : ordinalSet κ ∈ M) {d : ZFSet.{u}} (hd : d ∈ ordinalSet κ) (g : extension M w G) :
    ∃ b ∈ ordinalSet κ, ∀ i ∈ d, valueAt g.1 i ∈ ordinalSet κ → valueAt g.1 i ∈ b :=
  extension_bounds_values hκ.2.1 (chainCondition hκ hν hlt) modM m hw gen hk hd g

end
end Levy
