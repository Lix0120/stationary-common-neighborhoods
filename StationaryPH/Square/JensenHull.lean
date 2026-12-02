import StationaryPH.Square.JensenRegular
import StationaryPH.Square.JensenSystem

namespace Square.Jensen
open Set Forcing Forcing.SetFormula FirstOrder
open Constructible (ordinal mem_ordinal)
universe u
noncomputable section

namespace Hull
variable (S : Set ZFSet.{u})

/-- The transitive collapse of membership restricted to S. -/
def collapse (x : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range (fun y : {z : x.toSet // z.1 ∈ S} => collapse y.1.1)
termination_by x.rank
decreasing_by exact ZFSet.rank_lt_of_mem y.1.2

theorem mem_collapse {z x : ZFSet.{u}} : z ∈ collapse S x ↔ ∃ y ∈ x, y ∈ S ∧ collapse S y = z := by
  rw [collapse,ZFSet.mem_range]
  exact ⟨fun ⟨y,h⟩ => ⟨y.1.1,y.1.2,y.2,h⟩,fun ⟨y,hy,hs,h⟩ => ⟨⟨⟨y,hy⟩,hs⟩,h⟩⟩

theorem collapse_injective (ext : ∀ x y : S, (∀ z : S, z.1 ∈ x.1 ↔ z.1 ∈ y.1) → x = y) :
    Function.Injective (fun x : S => collapse S x.1) := by
  intro x y h
  obtain ⟨x,hx⟩ := x
  induction x using ZFSet.inductionOn generalizing y with
  | h x ih =>
    change collapse S x = collapse S y.1 at h
    apply ext
    intro z
    constructor
    · intro hz
      have hmem : collapse S z.1 ∈ collapse S y.1 := by rw [← h]; exact (mem_collapse S).2 ⟨z.1,hz,z.2,rfl⟩
      obtain ⟨v,hv,hS,e⟩ := (mem_collapse S).1 hmem
      have e' := @ih z.1 hz ⟨v,hS⟩ z.2 e.symm
      exact (congrArg Subtype.val e').symm ▸ hv
    · intro hz
      have hmem : collapse S z.1 ∈ collapse S x := by rw [h]; exact (mem_collapse S).2 ⟨z.1,hz,z.2,rfl⟩
      obtain ⟨v,hv,hS,e⟩ := (mem_collapse S).1 hmem
      have e' := @ih v hv z hS e
      exact congrArg Subtype.val e' ▸ hv

def model [Small.{u} S] : ZFSet.{u} := ZFSet.range (fun x : S => collapse S x.1)

theorem model_transitive [Small.{u} S] : (model S).IsTransitive := by
  intro x hx y hy
  obtain ⟨s,rfl⟩ := ZFSet.mem_range.1 hx
  obtain ⟨z,_,hz,h⟩ := (mem_collapse S).1 hy
  exact ZFSet.mem_range.2 ⟨⟨z,hz⟩,h⟩

def iso [Small.{u} S] (ext : ∀ x y : S, (∀ z : S, z.1 ∈ x.1 ↔ z.1 ∈ y.1) → x = y) :
    S ≃[setLanguage] (model S).toSet where
  toEquiv := Equiv.ofBijective (fun x : S => (⟨collapse S x.1,ZFSet.mem_range.2 ⟨x,rfl⟩⟩ : (model S).toSet))
    ⟨fun _ _ h => collapse_injective S ext (congrArg Subtype.val h),fun z => by
      obtain ⟨x,hx⟩ := ZFSet.mem_range.1 z.2; exact ⟨x,Subtype.ext hx⟩⟩
  map_fun' := fun {_} t => nomatch t
  map_rel' := fun {_} R => by
    cases R; intro v
    change collapse S (v 0).1 ∈ collapse S (v 1).1 ↔ (v 0).1 ∈ (v 1).1
    rw [mem_collapse]
    exact ⟨fun ⟨x,hx,hs,e⟩ => congrArg Subtype.val (collapse_injective S ext (a₁ := ⟨x,hs⟩) (a₂ := v 0) e) ▸ hx,
      fun h => ⟨(v 0).1,h,(v 0).2,rfl⟩⟩

theorem ext_of_elementary {t : ZFSet.{u}} (ht : t.IsTransitive)
    (e : S ↪ₑ[setLanguage] t.toSet) (he : ∀ x, (e x).1 = x.1)
    (x y : S) (h : ∀ z : S, z.1 ∈ x.1 ↔ z.1 ∈ y.1) : x = y := by
  let φ : Fml (Fin 2) := allSets fun l z => (isMem z (l 0)).iff (isMem z (l 1))
  let p : Fin 2 → S := ![x,y]
  have hs : φ.Realize p := by
    simp only [φ,realize_allSets,Language.Formula.realize_iff,realize_isMem,extend,Sum.elim_inr,Sum.elim_inl]; exact h
  have H := (e.map_formula φ p).2 hs
  simp only [φ,realize_allSets,Language.Formula.realize_iff,realize_isMem,extend,Sum.elim_inr,Sum.elim_inl] at H
  have eq : (e x).1 = (e y).1 := ext_on (W := t.toSet) (fun _ h => ht _ (e x).2 h) (fun _ h => ht _ (e y).2 h) H
  exact Subtype.ext ((he x).symm.trans (eq.trans (he y)))

/-- The inverse collapse of an elementary substructure of J_β. -/
theorem uncollapse {β : Ordinal.{u}} (e : S ↪ₑ[setLanguage] (level β).toSet) (he : ∀ x, (e x).1 = x.1) :
    ∃ γ : Ordinal.{u}, ∃ j : (level γ).toSet ↪ₑ[setLanguage] (level β).toSet,
      (∀ x : S, ∃ z : (level γ).toSet, z.1 = collapse S x.1 ∧ j z = e x) ∧
      ∀ z, ∃ x : S, j z = e x := by
  letI : Small.{u} S := small_of_injective e.injective
  let iso := Hull.iso S (ext_of_elementary S (level_transitive _) e he)
  obtain ⟨γ,hγ⟩ := exists_level_of_elementarilyEquivalent (model_transitive S)
    (Language.elementarilyEquivalent_iff.2 (fun φ => (e.map_sentence φ).symm.trans (iso.toElementaryEmbedding.map_sentence φ)))
  have h : ∃ j : (model S).toSet ↪ₑ[setLanguage] (level β).toSet,
      (∀ x : S, ∃ z : (model S).toSet, z.1 = collapse S x.1 ∧ j z = e x) ∧ ∀ z, ∃ x : S, j z = e x :=
    ⟨e.comp iso.symm.toElementaryEmbedding,fun x => ⟨iso x,rfl,congrArg e (iso.symm_apply_apply x)⟩,
      fun z => ⟨iso.symm z,rfl⟩⟩
  exact ⟨γ,hγ ▸ h⟩

theorem collapse_ordinal_of_all {δ : Ordinal.{u}} (hs : ∀ γ < δ, ordinal γ ∈ S) : collapse S (ordinal δ) = ordinal δ := by
  induction δ using WellFoundedLT.induction with
  | ind δ ih =>
    apply ZFSet.ext; intro z
    rw [mem_collapse,mem_ordinal]
    constructor
    · rintro ⟨y,hy,_,he⟩
      obtain ⟨γ,hγ,rfl⟩ := mem_ordinal.1 hy
      exact ⟨γ,hγ,(ih γ hγ (fun i hi => hs i (hi.trans hγ))).symm.trans he⟩
    · rintro ⟨γ,hγ,rfl⟩
      exact ⟨ordinal γ,mem_ordinal.2 ⟨γ,hγ,rfl⟩,hs γ hγ,ih γ hγ (fun i hi => hs i (hi.trans hγ))⟩

theorem collapse_ordinal {α δ : Ordinal.{u}} (hle : δ ≤ α)
    (hs : ∀ γ < α, ordinal γ ∈ S ↔ γ < δ) : collapse S (ordinal α) = ordinal δ := by
  apply ZFSet.ext; intro z
  rw [mem_collapse,mem_ordinal]
  have fix (γ) (hγ : γ < δ) := collapse_ordinal_of_all S (δ := γ) (fun i hi => (hs i ((hi.trans hγ).trans_le hle)).2 (hi.trans hγ))
  constructor
  · rintro ⟨y,hy,hm,h⟩
    obtain ⟨γ,hγ,rfl⟩ := mem_ordinal.1 hy
    have hδ := (hs γ hγ).1 hm
    exact ⟨γ,hδ,(fix γ hδ).symm.trans h⟩
  · rintro ⟨γ,hγ,rfl⟩
    exact ⟨ordinal γ,mem_ordinal.2 ⟨γ,hγ.trans_le hle,rfl⟩,(hs _ (hγ.trans_le hle)).2 hγ,fix γ hγ⟩

theorem collapse_inter_ordinal {α δ : Ordinal.{u}} (hle : δ ≤ α)
    (hs : ∀ γ < α, ordinal γ ∈ S ↔ γ < δ) (B : ZFSet.{u}) :
    collapse S (B ∩ ordinal α) = B ∩ ordinal δ := by
  apply ZFSet.ext; intro z
  rw [mem_collapse,ZFSet.mem_inter]
  have fix (γ) (hγ : γ < δ) := collapse_ordinal_of_all S (δ := γ) (fun i hi => (hs i ((hi.trans hγ).trans_le hle)).2 (hi.trans hγ))
  constructor
  · rintro ⟨y,hy,hm,he⟩
    obtain ⟨hB,hA⟩ := ZFSet.mem_inter.1 hy
    obtain ⟨γ,hγ,rfl⟩ := mem_ordinal.1 hA
    have hδ := (hs γ hγ).1 hm
    have eq := (fix γ hδ).symm.trans he
    exact ⟨eq ▸ hB,mem_ordinal.2 ⟨γ,hδ,eq⟩⟩
  · rintro ⟨hB,hd⟩
    obtain ⟨γ,hγ,rfl⟩ := mem_ordinal.1 hd
    exact ⟨ordinal γ,ZFSet.mem_inter.2 ⟨hB,mem_ordinal.2 ⟨γ,hγ.trans_le hle,rfl⟩⟩,
      (hs γ (hγ.trans_le hle)).2 hγ,fix γ hγ⟩

end Hull
end
end Square.Jensen
