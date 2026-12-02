import StationaryPH.Levy.SmallPreservationValues

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V M : Set ZFSet.{u}} {Λ : Cardinal.{u}} {P : Type u} [Preorder P] [OrderTop P]
variable {w : P → ZFSet.{u}} {G : Set P} {s : ZFSet.{u}}

/-- A set of size less than Λ is the range of an ordinal enumeration in V. -/
theorem mem_of_small_enumerations (v : ZFCMinus V) (m : ZFCMinus M)
    {a : ZFSet.{u}} (ha : a ∈ V) (hs : size a < Λ)
    (cl : ∀ (δ : Ordinal.{u}), δ < Λ.ord → ∀ f : δ.toType → ZFSet.{u},
      (∀ i, f i ∈ a) → graph ordinalValue f ∈ V → graph ordinalValue f ∈ M) : a ∈ M := by
  obtain ⟨o,ho,t,ht⟩ := v.wellOrder ⟨a,ha⟩
  have hcard : size o.1 = size a := mk_congr (((equivShrink _).symm.trans t).trans (equivShrink _))
  obtain ⟨b,hb⟩ := ZFSet.mem_range.1 (mem_of_ordinal_of_size_lt ho (hcard ▸ hs))
  let δ := Ordinal.typein (α := Λ.ord.toType) (· < ·) b
  have hd : δ < Λ.ord := Ordinal.typein_lt_self b
  let e := Ordinal.principalSegToType hd
  have top : e.top = b := (Ordinal.typein (α := Λ.ord.toType) (· < ·)).injective ((Ordinal.typein_top e).trans (Ordinal.type_toType δ))
  have he : ZFSet.range (ordinalValue (K := δ.toType)) = o.1 :=
    (range_ordinalValue_principal e).trans ((congrArg ordinalValue top).trans hb)
  let i (x : δ.toType) : o.1.toSet := ⟨ordinalValue x,he ▸ ZFSet.mem_range.2 ⟨x,rfl⟩⟩
  have sur : Function.Surjective i := by
    intro z; obtain ⟨x,hx⟩ := ZFSet.mem_range.1 (show z.1 ∈ ZFSet.range (ordinalValue (K := δ.toType)) from he.symm ▸ z.2)
    exact ⟨x,Subtype.ext hx⟩
  let f (x : δ.toType) := (t (i x)).1
  have eq : graph ordinalValue f = graph (fun x : o.1.toSet => x.1) (fun x => (t x).1) := by
    apply ZFSet.ext; intro z; change z ∈ ZFSet.range _ ↔ z ∈ ZFSet.range _
    rw [ZFSet.mem_range,ZFSet.mem_range]
    exact ⟨fun ⟨x,h⟩ => ⟨i x,h⟩,fun ⟨x,h⟩ => by obtain ⟨j,rfl⟩ := sur x; exact ⟨j,h⟩⟩
  have hf := m.graphRange_mem (cl δ hd f (fun x => (t (i x)).2) (eq.symm ▸ ht))
  rw [graphRange_graph] at hf
  have range : ZFSet.range f = a := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_range]
    exact ⟨fun ⟨x,e⟩ => e ▸ (t (i x)).2,fun hz => by
      obtain ⟨x,h⟩ := sur (t.symm ⟨z,hz⟩); refine ⟨x,?_⟩; simp [f,h]⟩
  exact range ▸ hf

/-- A model closed under ground sequences of length less than Λ contains each ground set of fewer than Λ of its elements. -/
theorem mem_of_small_subset (v : ZFCMinus V) (m : ZFCMinus M) (cl : ClosedSequencesIn V M Λ)
    {a : ZFSet.{u}} (ha : a ∈ V) (hs : size a < Λ) (sub : a.toSet ⊆ M) : a ∈ M :=
  mem_of_small_enumerations v m ha hs (fun δ hd f hf => cl δ hd f (fun i => sub (hf i)))

/-- Small forcing preserves agreement on subsets of each ground set of size less than Λ. -/
theorem small_subset_extension (v : ZFCMinus V) (m : ZFCMinus M) (p : PosetIn V w) (q : PosetIn M w)
    (hw : Function.Injective w) (gen : GenericOver V w G) (cl : ClosedSequencesIn V M Λ)
    (hΛ : ℵ₀ ≤ Λ) (hp : size (ZFSet.range w) < Λ)
    {a x : ZFSet.{u}} (ha : a ∈ M) (hav : a ∈ V) (hs : size a < Λ) (hx : x ⊆ a)
    (hX : x ∈ extension V w G) : x ∈ extension M w G := by
  let d := groundElement a
  have he : ZFSet.range d = a := range_groundElement a
  obtain ⟨τ,ht,hv⟩ := exists_name_powerIn v p hw gen d (he.symm ▸ hav) x (mem_powerIn.2 ⟨he.symm ▸ hx,hX⟩)
  obtain ⟨sub,ground⟩ := mem_powerIn.1 ht
  have hcheck := m.checkImage_mem (q.conditions ⊤) d (he.symm ▸ ha)
  have hR : checkRectangle d w ∈ M := m.prod_mem hcheck q.carrier
  have small : size (checkRectangle d w) < Λ := (size_product_le _ _).trans_lt (mul_lt_of_lt hΛ ((card_range_le _).trans_lt hs) hp)
  refine ⟨τ,mem_of_small_subset v m cl ground ((size_mono sub).trans_lt small) ?_,hv⟩
  exact fun _ h => m.transitive hR (sub h)

/-- Relative closure of M[G] under the sequences in V[G] of length less than Λ, for a forcing of size less than Λ. -/
theorem closedSequencesIn_small_extension (v : ZFCMinus V) (hs : s ∈ V) (m : ZFCMinus s.toSet)
    (hΛ : Λ.IsRegular) (hk : kappaSet Λ ∈ s.toSet) (cl : ClosedSequencesIn V s.toSet Λ)
    (index : Λ.ord.toType ≃ Shrink.{u} s.toSet) (hindex : graph (vertex Λ) (groundElement s ∘ index) ∈ V)
    (p : PosetIn V w) (q : PosetIn s.toSet w) (hw : Function.Injective w)
    (gen : GenericOver V w G) (hp : size (ZFSet.range w) < Λ) :
    ClosedSequencesIn (extension V w G) (extension s.toSet w G) Λ := by
  let W := extension V w G
  let T := extension s.toSet w G
  have sV : s.toSet ⊆ V := fun _ h => v.transitive hs h
  have sub : T ⊆ W := fun _ ⟨τ,hτ,h⟩ => ⟨τ,sV hτ,h⟩
  have gs : GenericOver s.toSet w G := ⟨gen.up,gen.dir,fun D hD => gen.meets D (sV hD)⟩
  have wm := p.extension_zfc v hw gen
  have tm := q.extension_zfc m hw gs
  have ground := ground_subset_extension m (q.conditions ⊤) (gs.top_mem q)
  have hK : ordinalSet Λ ∈ s.toSet := by change ZFSet.range (vertex Λ) ∈ s.toSet; rwa [range_eq_subsetCode]
  have coord (b : Λ.ord.toType) : vertex Λ b ∈ s.toSet := m.transitive hK (ZFSet.mem_range.2 ⟨b,rfl⟩)
  intro δ hd f hf hF
  let D := ZFSet.range (ordinalValue (K := δ.toType))
  let e := Ordinal.principalSegToType hd
  have dM : D ∈ s.toSet := by rw [show D = _ from range_ordinalValue_principal e]; exact coord _
  have ds : size D < Λ := (card_range_le _).trans_lt ((Cardinal.mk_toType δ).trans_lt (Cardinal.lt_ord.1 hd))
  choose τ hτ eval using hf
  let ξ (i : δ.toType) := index.symm (equivShrink s.toSet ⟨(τ i).code w,hτ i⟩)
  have ξe (i) : groundElement s (index (ξ i)) = (τ i).code w := by simp [ξ,groundElement]
  obtain ⟨b,hb⟩ := Extraction.exists_strict_bound hΛ (s := Set.range ξ)
    (mk_range_le.trans_lt ((Cardinal.mk_toType δ).trans_lt (Cardinal.lt_ord.1 hd)))
  let enum := graph (vertex Λ) (groundElement s ∘ index)
  let B := ZFSet.range (fun j => valueAt enum (groundElement (vertex Λ b) j))
  have hbV : ZFSet.range (groundElement (vertex Λ b)) ∈ V := (range_groundElement _).symm ▸ sV (coord b)
  have hB : B ∈ V := v.termImage_mem hbV (.app (.param hindex) .input)
  have hBs : size B < Λ := (card_range_le _).trans_lt (size_lt_of_mem (ZFSet.mem_range.2 ⟨b,rfl⟩))
  have BM : B ∈ s.toSet := by
    apply mem_of_small_subset v m cl hB hBs
    rintro z hz; obtain ⟨k,rfl⟩ := ZFSet.mem_range.1 hz
    have h : groundElement (vertex Λ b) k ∈ vertex Λ b := ((equivShrink _).symm k).2
    obtain ⟨l,_,hl⟩ := mem_ordinalValue_iff.1 h
    change valueAt enum (groundElement (vertex Λ b) k) ∈ s.toSet
    rw [← hl,show valueAt enum (vertex Λ l) = _ from valueAt_graph ordinalValue_injective l]
    exact ((equivShrink s.toSet).symm (index l)).2
  have namesB (i) : (τ i).code w ∈ B := by
    have hξ := ordinalValue_mem_of_lt (hb _ ⟨i,rfl⟩)
    let k := equivShrink (vertex Λ b).toSet ⟨vertex Λ (ξ i),hξ⟩
    apply ZFSet.mem_range.2; refine ⟨k,?_⟩
    change valueAt enum (groundElement (vertex Λ b) k) = (τ i).code w
    rw [show groundElement (vertex Λ b) k = vertex Λ (ξ i) from by simp [groundElement,k],valueAt_graph ordinalValue_injective]
    exact ξe i
  obtain ⟨E,hE,ev⟩ := materialEvaluation m BM q hw gs
  let C := modelNameCodes B w
  have cm : C ∈ s.toSet := modelNameCodes_mem m q BM
  let F := graph ordinalValue f
  let ρ : Fin 3 → W := ![⟨C,sub (ground cm)⟩,⟨E,sub hE⟩,⟨F,hF⟩]
  let φ : Fml (Unit ⊕ (Unit ⊕ Fin 3)) := isMem (.inr (.inl ())) (.inr (.inr 0)) ⊓ exSets fun j y =>
    isValue y (j (.inr (.inr 1))) (j (.inr (.inl ()))) ⊓ isValue y (j (.inr (.inr 2))) (j (.inl ()))
  have sem (x z : W) : φ.Realize (relationEnv x z ρ) ↔ z.1 ∈ C ∧ valueAt E z.1 = valueAt F x.1 := by
    simp only [φ,Language.Formula.realize_inf,realize_isMem,realize_exSets,realize_isValue wm.transitive,
      relationEnv,extend,Sum.elim_inl,Sum.elim_inr]
    change (_ ∧ ∃ y : W, y.1 = valueAt E z.1 ∧ y.1 = valueAt F x.1) ↔ _
    exact and_congr_right (fun _ => ⟨fun ⟨_,h,k⟩ => h.symm.trans k,
      fun h => ⟨⟨_,valueAt_mem_model wm.separationReplacement (sub hE) z.2⟩,rfl,h⟩⟩)
  obtain ⟨u,hu,rel⟩ := wm.uniformize φ ρ ⟨D,sub (ground dM)⟩ (by
    intro x hx
    obtain ⟨i,hi⟩ := ZFSet.mem_range.1 hx
    let z : W := ⟨(τ i).code w,sub (ground (hτ i))⟩
    refine ⟨z,(sem _ _).2 ⟨ZFSet.mem_sep.2 ⟨namesB i,τ i,rfl⟩,?_⟩⟩
    rw [← hi,show valueAt E z.1 = _ from ev ⟨τ i,namesB i⟩,valueAt_graph ordinalValue_injective]
    exact eval i)
  let g := graph (fun i : D.toSet => i.1) (fun i => (u i).1)
  have row (i : D.toSet) := (sem _ _).1 (rel i)
  have bound : g ⊆ ZFSet.prod D B := by
    intro z hz; obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hz
    exact ZFSet.pair_mem_prod.2 ⟨i.2,(ZFSet.mem_sep.1 (row i).1).1⟩
  have pairM := m.prod_mem dM BM
  have hgT := small_subset_extension v m p q hw gen cl hΛ.1 hp pairM (sV pairM)
    ((size_product_le D B).trans_lt (mul_lt_of_lt hΛ.1 ds hBs)) bound hu
  have point (i : δ.toType) : valueAt E (valueAt g (ordinalValue i)) = f i := by
    let k : D.toSet := ⟨ordinalValue i,ZFSet.mem_range.2 ⟨i,rfl⟩⟩
    exact (congrArg (valueAt E) (valueAt_graph (f := fun i => (u i).1) Subtype.val_injective k)).trans
      ((row k).2.trans (valueAt_graph ordinalValue_injective i))
  have H := tm.termImage_mem (v := ordinalValue (K := δ.toType)) (ground dM)
    (Term.pair .input (.app (.param hE) (.app (.param hgT) .input)))
  change ZFSet.range (fun i => ZFSet.pair (ordinalValue i) (valueAt E (valueAt g (ordinalValue i)))) ∈ T at H
  simpa only [point,graph] using H

end
end Levy
