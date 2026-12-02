import StationaryPH.Iteration.ImageCarrier

namespace Threading.Material
open Set FirstOrder Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {M N : Set ZFSet.{u}} {κ : Cardinal.{u}} {A : Type u} [AddCommGroup A]

private theorem j_mem (j : M ↪ₑ[setLanguage] N) (x y : M) (h : x.1 ∈ y.1) : (j x).1 ∈ (j y).1 := by
  let ρ : Fin 2 → M := ![x,y]
  exact (realize_isMem (j ∘ ρ) 0 1).1 ((j.map_formula _ ρ).2 ((realize_isMem ρ 0 1).2 h))

private theorem j_pair (W : ZFCMinus M) (V : ZFCMinus N) (j : M ↪ₑ[setLanguage] N)
    {x y : ZFSet.{u}} (h : ZFSet.pair x y ∈ M) : Elementary.map j (ZFSet.pair x y) = ZFSet.pair (Elementary.map j x) (Elementary.map j y) := by
  have mem := coordinates_mem W.transitive (show ({ZFSet.pair x y} : ZFSet) ∈ M from W.insert_mem h W.empty_mem)
    (ZFSet.mem_singleton.2 rfl : ZFSet.pair x y ∈ ({ZFSet.pair x y} : ZFSet))
  let ρ : Fin 3 → M := ![⟨_,h⟩,⟨_,mem.1⟩,⟨_,mem.2⟩]
  rw [Elementary.map_val _ h,Elementary.map_val _ mem.1,Elementary.map_val _ mem.2]
  exact (realize_isPair V.transitive (j ∘ ρ) 0 1 2).1 ((j.map_formula _ ρ).2 ((realize_isPair W.transitive ρ 0 1 2).2 rfl))

/-- If j fixes the ordinals below κ, j fixes a set of size below κ whose elements are fixed. -/
theorem fixed_small (W : ZFCMinus M) (V : ZFCMinus N) (j : M ↪ₑ[setLanguage] N)
    (fix : ∀ x ∈ Levy.ordinalSet κ, Elementary.map j x = x)
    {p : ZFSet.{u}} (hp : p ∈ M) (hs : Levy.size p < κ)
    (hf : ∀ x ∈ p, Elementary.map j x = x) : Elementary.map j p = p := by
  obtain ⟨o,ho,e,hg⟩ := W.wellOrder ⟨_,hp⟩
  let g := graph (fun i : o.1.toSet => i.1) (fun i => (e i).1)
  have hoc : Levy.size o.1 = Levy.size p := mk_congr (((equivShrink _).symm.trans e).trans (equivShrink _))
  have hok := Levy.mem_of_ordinal_of_size_lt ho (hoc ▸ hs)
  let φ : Fml (Fin 3) := allIn 0 fun i y => exIn (i 1) fun k a => isValue (k y) (k (i 2)) a
  let ρ : Fin 3 → M := ![⟨_,hp⟩,o,⟨g,hg⟩]
  have formula {T : Set ZFSet.{u}} (t : Transitive T) (ρ : Fin 3 → T) :
      φ.Realize ρ ↔ ∀ y ∈ (ρ 0).1, ∃ a ∈ (ρ 1).1, y = valueAt (ρ 2).1 a := by
    simp only [φ,realize_allIn t,realize_exIn t,realize_isValue t,extend,Sum.elim_inl,Sum.elim_inr,exists_prop]
  have H := (formula V.transitive (j ∘ ρ)).1 ((j.map_formula _ ρ).2 ((formula W.transitive ρ).2 (fun y hy => by
    let i := e.symm ⟨y,hy⟩
    exact ⟨i.1,i.2,(congrArg Subtype.val (e.apply_symm_apply (⟨y,hy⟩ : p.toSet))).symm.trans
      (valueAt_graph (f := fun i => (e i).1) Subtype.val_injective i).symm⟩)))
  rw [Elementary.map_val j hp]
  apply ZFSet.ext; intro z
  constructor
  · intro hz
    obtain ⟨a,ha,hz⟩ := H z hz
    change a ∈ (j o).1 at ha
    rw [← Elementary.map_val j o.2,fix _ hok] at ha
    let i : o.1.toSet := ⟨a,ha⟩
    have hm := Elementary.map_valueAt j W.separationReplacement V.separationReplacement (show g ∈ M from hg) (W.transitive o.2 ha)
    change Elementary.map _ (valueAt g i.1) = _ at hm
    rw [valueAt_graph Subtype.val_injective i,hf _ (e i).2,fix _ ((Levy.ordinalSet_isOrdinal κ).mem_trans ha hok),Elementary.map_val j hg] at hm
    exact (hz.trans hm.symm).symm ▸ (e i).2
  · intro hz
    have h := j_mem j ⟨z,W.transitive hp hz⟩ ⟨_,hp⟩ hz
    rwa [← Elementary.map_val j (W.transitive hp hz),hf z hz] at h

private abbrev K (κ : Cardinal.{u}) := κ.ord.toType

theorem size_code (hu : ℵ₀ < κ) (c : A ↪ ZFSet.{u}) (p : Approx (K κ) A) : Levy.size (p.code (entryCoding c)) < κ := by
  let D := Iic p.height
  let f : D ⊕ (D × D × D) → ZFSet.{u} := Sum.elim (fun a => mark (ordinalValue a.1)) (fun t =>
    if h : t.1.1 < t.2.1.1 ∧ t.2.2.1 < t.1.1 then
      tag (ordinalValue t.1.1) (ordinalValue t.2.1.1) (ordinalValue t.2.2.1) (c (p.rows t.1 t.2.1 h.1 ⟨t.2.2.1,h.2⟩)) else ∅)
  have sub : p.code (entryCoding c) ⊆ ZFSet.range f := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_subsetCode.1 hz
    cases i with
    | inl a => exact ZFSet.mem_range.2 ⟨.inl ⟨a,(show a < p.height from hi).le⟩,rfl⟩
    | inr t =>
      obtain ⟨hb,he⟩ := hi
      let a : D := ⟨t.a,t.lt.le.trans hb⟩
      let b : D := ⟨t.b,hb⟩
      let x : D := ⟨t.x.1,(show t.x.1 < t.a from t.x.2).le.trans (t.lt.le.trans hb)⟩
      have h : a.1 < b.1 ∧ x.1 < a.1 := ⟨t.lt,t.x.2⟩
      refine ZFSet.mem_range.2 ⟨.inr (a,b,x),?_⟩
      simp only [f,Sum.elim_inr,dif_pos h]
      exact congrArg (fun y => tag (ordinalValue t.a) (ordinalValue t.b) (ordinalValue t.x.1) (c y)) he
  have hD : #D < κ := Extraction.mk_Iic_lt hu p.height
  apply (Levy.size_mono sub).trans_lt ((card_range_le f).trans_lt ?_)
  simp only [mk_sum,mk_prod,lift_id]
  exact add_lt_of_lt hu.le hD (mul_lt_of_lt hu.le hD (mul_lt_of_lt hu.le hD hD))

theorem fixed_code (W : ZFCMinus M) (V : ZFCMinus N) (j : M ↪ₑ[setLanguage] N) (hu : ℵ₀ < κ)
    (fix : ∀ x ∈ Levy.ordinalSet κ, Elementary.map j x = x) (fix0 : Elementary.map j ∅ = ∅)
    (c : A ↪ ZFSet.{u}) (vals : ∀ a, Elementary.map j (c a) = c a)
    (p : Approx (K κ) A) (hp : p.code (entryCoding c) ∈ M) : Elementary.map j (p.code (entryCoding c)) = p.code (entryCoding c) := by
  apply fixed_small W V j fix hp (size_code hu c p)
  intro z hz
  have hzM := W.transitive hp hz
  obtain ⟨i,hi,rfl⟩ := mem_subsetCode.1 hz
  have h (i : K κ) := fix _ (ZFSet.mem_range.2 ⟨i,rfl⟩)
  cases i with
  | inl a =>
    change ZFSet.pair ∅ (ordinalValue a) ∈ M at hzM
    exact (j_pair W V j hzM).trans (congrArg₂ ZFSet.pair fix0 (h a))
  | inr t =>
    change tag _ _ _ _ ∈ M at hzM
    let l := ZFSet.pair (ordinalValue t.a) (ordinalValue t.b)
    let r := ZFSet.pair (ordinalValue t.x.1) (c t.value)
    have hr := coordinates_mem W.transitive hp (show ZFSet.pair l r ∈ p.code (entryCoding c) from hz)
    exact (j_pair W V j hzM).trans (congrArg₂ ZFSet.pair
      ((j_pair W V j hr.1).trans (congrArg₂ ZFSet.pair (h t.a) (h t.b)))
      ((j_pair W V j hr.2).trans (congrArg₂ ZFSet.pair (h _) (vals t.value))))

theorem fixed_group [Countable A] (W : ZFCMinus M) (V : ZFCMinus N) (j : M ↪ₑ[setLanguage] N) (hu : ℵ₀ < κ)
    (fix : ∀ x ∈ Levy.ordinalSet κ, Elementary.map j x = x) (c : A ↪ ZFSet.{u}) (vals : ∀ a, Elementary.map j (c a) = c a)
    (d : ZFSet.range c ∈ M) (sub : groupSub c ∈ M) :
    Elementary.map j (ZFSet.range c) = ZFSet.range c ∧ Elementary.map j (groupSub c) = groupSub c := by
  constructor
  · apply fixed_small W V j fix d ((card_range_le c).trans_lt ((mk_le_aleph0 (α := A)).trans_lt hu))
    rintro _ hz; obtain ⟨a,rfl⟩ := ZFSet.mem_range.1 hz; exact vals a
  · let f (x : A × A) := ZFSet.pair (ZFSet.pair (c x.1) (c x.2)) (c (x.1 - x.2))
    have size : Levy.size (groupSub c) < κ := (card_range_le f).trans_lt ((mk_le_aleph0 (α := A × A)).trans_lt hu)
    apply fixed_small W V j fix sub size
    intro z hz
    have hzM := W.transitive sub hz
    obtain ⟨a,rfl⟩ := ZFSet.mem_range.1 hz
    have hkey := (coordinates_mem W.transitive sub hz).1
    exact (j_pair W V j hzM).trans (congrArg₂ ZFSet.pair
      ((j_pair W V j hkey).trans (congrArg₂ ZFSet.pair (vals a.1) (vals a.2))) (vals _))

end
end Threading.Material
