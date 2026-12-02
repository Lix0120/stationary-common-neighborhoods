import StationaryPH.Forcing.Mixing
import StationaryPH.Forcing.Truth

namespace Forcing
open Set Cardinal
universe u
variable {P : Type u}

namespace Name

theorem mem_val_iff_tag (x : Name P) (G : Set P) (z : ZFSet.{u}) :
    z ∈ x.val G ↔ ∃ i : x.index, x.condition i ∈ G ∧ (x.child i).val G = z := by
  cases x
  simp [val,ZFSet.mem_range,index,condition,child]

theorem exists_tag_of_pair_mem_code (w : P → ZFSet.{u}) {b t : ZFSet.{u}} (x : Name P)
    (h : ZFSet.pair b t ∈ x.code w) :
    ∃ i : x.index, (x.child i).code w = b ∧ w (x.condition i) = t := by
  cases x with | mk ι y s =>
    obtain ⟨i,hi⟩ := ZFSet.mem_range.1 h
    exact ⟨i,ZFSet.pair_inj.1 hi⟩

/-- Evaluation depends only on the ordinary set code of a name. -/
theorem val_eq_of_code_eq (w : P → ZFSet.{u}) (hw : Function.Injective w) (G : Set P)
    {x y : Name P} (he : x.code w = y.code w) : x.val G = y.val G := by
  induction x generalizing y with | mk ι x s ih =>
    apply ZFSet.ext
    intro z
    rw [mem_val_iff_tag,mem_val_iff_tag]
    constructor
    · rintro ⟨i,hG,rfl⟩
      have hp := pair_mem_code w (.mk ι x s) i
      rw [he] at hp
      obtain ⟨j,hj,ht⟩ := exists_tag_of_pair_mem_code w y hp
      exact ⟨j,hw ht ▸ hG,(ih i hj.symm).symm⟩
    · rintro ⟨j,hG,rfl⟩
      have hp := pair_mem_code w y j
      rw [← he] at hp
      obtain ⟨i,hi,ht⟩ := exists_tag_of_pair_mem_code w (.mk ι x s) hp
      exact ⟨i,hw ht ▸ hG,ih i hi⟩

end Name

/-- Evaluation of an arbitrary coded name preserves the hereditary bound. -/
theorem hereditarySize_val {κ : Cardinal.{u}} (w : P → ZFSet.{u}) (hw : Function.Injective w)
    (G : Set P) (τ : Name P) (hτ : HasHereditarySizeLE κ (τ.code w)) :
    HasHereditarySizeLE κ (τ.val G) := by
  classical
  obtain ⟨T,hT,ht,hκ⟩ := hτ
  let eval (z : ZFSet.{u}) := if h : ∃ x : Name P, x.code w = z then h.choose.val G else ∅
  have he (x : Name P) : eval (x.code w) = x.val G := by
    have hx : ∃ y : Name P, y.code w = x.code w := ⟨x,rfl⟩
    simp only [eval,dif_pos hx]
    exact Name.val_eq_of_code_eq w hw G hx.choose_spec
  let I := Shrink.{u} T.toSet
  let f (i : I) := eval (((equivShrink T.toSet).symm i).val)
  have hi {z : ZFSet.{u}} (hz : z ∈ T) : eval z ∈ ZFSet.range f :=
    ZFSet.mem_range.2 ⟨equivShrink T.toSet ⟨z,hz⟩,by simp [f]⟩
  refine ⟨ZFSet.range f,?_,he τ ▸ hi ht,(card_range_le f).trans hκ⟩
  intro v hv z hz
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hv
  let a := (equivShrink T.toSet).symm i
  change z ∈ eval a.val at hz
  by_cases h : ∃ x : Name P, x.code w = a.val
  · obtain ⟨x,hx⟩ := h
    rw [← hx,he] at hz
    obtain ⟨j,_,rfl⟩ := (x.mem_val_iff_tag G z).1 hz
    have hxT : x.code w ∈ T := hx ▸ a.prop
    have h₁ := hT _ hxT (x.pair_mem_code w j)
    have h₂ := hT _ h₁ (ZFSet.mem_pair.2 (Or.inl rfl))
    exact he (x.child j) ▸ hi (hT _ h₂ (ZFSet.mem_singleton.2 rfl))
  · simp only [eval,dif_neg h,ZFSet.not_mem_empty] at hz

/-- Evaluations of the names from a transitive class form a transitive class. -/
theorem extension_transitive (W : Set ZFSet.{u}) (w : P → ZFSet.{u}) (G : Set P)
    (hW : ∀ {a b}, b ∈ W → a ∈ b → a ∈ W) {x y : ZFSet.{u}}
    (hx : x ∈ extension W w G) (hy : y ∈ x) : y ∈ extension W w G := by
  obtain ⟨τ,hτ,rfl⟩ := hx
  obtain ⟨i,_,rfl⟩ := (τ.mem_val_iff_tag G _).1 hy
  cases τ with | mk ι a s =>
    exact ⟨a i,hereditaryNames_of_transitive W w hW ι a s hτ i,rfl⟩

/-- The passage from generic local representatives to one name in the last paragraph
of Lemma 3.1(2), using the atomic truth lemma and maximal-antichain mixing. -/
theorem small_name_of_generic_values [Preorder P] [OrderTop P] {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (w : P → ZFSet.{u}) (hw : Function.Injective w) (hP : HasHereditarySizeLE κ (ZFSet.range w))
    {T : Set (Name P)} (hT : HereditaryNames T) {τ : Name P} (hτ : τ ∈ T)
    (localRep : ∀ p : P, ∃ G : Set P, p ∈ G ∧ AtomicGeneric T G ∧
      ∃ σ ∈ T, HasHereditarySizeLE κ (σ.code w) ∧ τ.val G = σ.val G) :
    ∃ σ : Name P, HasHereditarySizeLE κ (σ.code w) ∧ Name.ForcesEq τ σ ⊤ := by
  apply exists_small_mix hκ w hw hP τ
  intro p
  obtain ⟨G,hp,hG,σ,hσ,hs,he⟩ := localRep p
  obtain ⟨q,hq,hf⟩ := (hG.eq_iff hT hτ hσ).1 he
  obtain ⟨r,_,hrp,hrq⟩ := hG.dir p hp q hq
  exact ⟨r,hrp,σ,hs,Name.forcesEq_mono hrq hf⟩

end Forcing
