import StationaryPH.Levy.Factorization

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section

/-- A critical-point embedding and the ground Lévy collapse. -/
structure Embedding (ν κ : Cardinal.{u}) (M N : Set ZFSet.{u}) where
  source : ZFCMinus M
  target : ZFCMinus N
  j : M ↪ₑ[setLanguage] N
  infinite : ℵ₀ ≤ ν
  lt : ν < κ
  kappa_mem : ordinalSet κ ∈ M
  fixed : ∀ x ∈ ordinalSet κ, Elementary.map j x = x
  moved : ordinalSet κ ∈ (j ⟨_,kappa_mem⟩).1
  ground_mem : carrier univ ν (ordinalSet ν) (ordinalSet κ) ∈ M

namespace Embedding
variable {ν κ : Cardinal.{u}} {M N : Set ZFSet.{u}} (E : Embedding ν κ M N)
abbrev ground := carrier (univ : Set ZFSet.{u}) ν (ordinalSet ν) (ordinalSet κ)
abbrev image := (E.j ⟨_,E.kappa_mem⟩).1

include E in
theorem nu_lt : ordinalSet ν ∈ ordinalSet κ :=
  mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal ν) ((size_ordinalSet ν).trans_lt E.lt)
include E in
theorem nu_mem : ordinalSet ν ∈ M := E.source.transitive E.kappa_mem E.nu_lt
theorem image_nu : (E.j ⟨_,E.nu_mem⟩).1 = ordinalSet ν :=
  (Elementary.map_val E.j E.nu_mem).symm.trans (E.fixed _ E.nu_lt)

private def transF {α : Type} (h : α) : Fml α := allIn h fun i z => isSubset z (i h)

private theorem realize_transF {T : Set ZFSet.{u}} (ht : Transitive T) {α : Type} (ρ : α → T) (h : α) :
    (transF h).Realize ρ ↔ (ρ h).1.IsTransitive := by
  simp only [transF,realize_allIn ht,realize_isSubset ht,extend,Sum.elim_inl,Sum.elim_inr]; rfl

theorem image_trans : E.image.IsTransitive := by
  let ρ := fun _ : Unit => (⟨_,E.kappa_mem⟩ : M)
  exact (realize_transF E.target.transitive (E.j ∘ ρ) ()).1
    ((E.j.map_formula (transF ()) ρ).2 ((realize_transF E.source.transitive ρ ()).2 (ordinalSet_isOrdinal κ).isTransitive))

def cut : Cut N ν where
  model := E.target
  infinite := E.infinite
  l := ordinalSet ν
  m := ordinalSet κ
  h := E.image
  lm := (ordinalSet_isOrdinal κ).subset_of_mem E.nu_lt
  mh := E.image_trans.subset_of_mem E.moved
  trans := E.image_trans
  index_mem := E.image_nu ▸ (E.j ⟨_,E.nu_mem⟩).2
  middle_mem := E.target.transitive (E.j ⟨_,E.kappa_mem⟩).2 E.moved
  upper_mem := (E.j ⟨_,E.kappa_mem⟩).2

private def definesCarrier {α : Type} (d l h c : α) : Fml α :=
  allSets fun i p => (isMem p (i c)).iff (validF (i d) (i l) (i h) p)

private theorem realize_definesCarrier {T : Set ZFSet.{u}} (modT : ZFCMinus T) {α : Type}
    (ρ : α → T) (d l h c : α) (hd : (ρ d).1 = ordinalSet ν) :
    (definesCarrier d l h c).Realize ρ ↔ ∀ p : T, p.1 ∈ (ρ c).1 ↔ Valid ν (ρ l).1 (ρ h).1 p.1 := by
  simp only [definesCarrier,realize_allSets,Language.Formula.realize_iff,realize_isMem]
  exact forall_congr' fun p => iff_congr Iff.rfl (realize_validF modT _ _ _ _ _ hd)

theorem image_ground : (E.j ⟨_,E.ground_mem⟩).1 = E.cut.R.carrier := by
  let ρ : Fin 3 → M := ![⟨_,E.nu_mem⟩,⟨_,E.kappa_mem⟩,⟨_,E.ground_mem⟩]
  have H := (realize_definesCarrier E.source ρ 0 0 1 2 rfl).2 (by
    intro p; exact (mem_carrier (M := univ) (ν := ν) (l := ordinalSet ν) (h := ordinalSet κ) (p := p.1)).trans ⟨And.right,fun h => ⟨trivial,h⟩⟩)
  have h := (realize_definesCarrier E.target (E.j ∘ ρ) 0 0 1 2 E.image_nu).1
    ((E.j.map_formula _ ρ).2 H)
  apply ZFSet.ext; intro p
  change p ∈ (E.j ⟨_,E.ground_mem⟩).1 ↔ p ∈ carrier N ν (ordinalSet ν) E.image
  rw [mem_carrier]
  have next (hp : p ∈ N) : p ∈ (E.j ⟨_,E.ground_mem⟩).1 ↔ Valid ν (ordinalSet ν) E.image p := by
    have t := h ⟨p,hp⟩
    change _ ↔ Valid ν (E.j ⟨_,E.nu_mem⟩).1 E.image p at t
    rwa [E.image_nu] at t
  exact ⟨fun hx => let hp := E.target.transitive (E.j ⟨_,E.ground_mem⟩).2 hx; ⟨hp,(next hp).1 hx⟩,
    fun ⟨hp,hv⟩ => (next hp).2 hv⟩

private def coversF {α : Type} (o g p : α) : Fml α :=
  allIn p fun i z => exIn (i o) fun j a => isValue (j z) (j (i g)) a

private theorem realize_coversF {T : Set ZFSet.{u}} (ht : Transitive T) {α : Type} (ρ : α → T) (o g p : α) :
    (coversF o g p).Realize ρ ↔ ∀ z ∈ (ρ p).1, ∃ a ∈ (ρ o).1, z = valueAt (ρ g).1 a := by
  simp only [coversF,realize_allIn ht,realize_exIn ht,realize_isValue ht,extend,Sum.elim_inl,Sum.elim_inr,exists_prop]

theorem map_mem {a b : ZFSet.{u}} (hb : b ∈ M) (ha : a ∈ b) :
    Elementary.map E.j a ∈ Elementary.map E.j b := by
  have haM := E.source.transitive hb ha
  let ρ : Fin 2 → M := ![⟨_,haM⟩,⟨_,hb⟩]
  rw [Elementary.map_val _ haM,Elementary.map_val _ hb]
  exact (realize_isMem (E.j ∘ ρ) 0 1).1 ((E.j.map_formula _ ρ).2 ((realize_isMem ρ 0 1).2 ha))

theorem map_pair {a b : ZFSet.{u}} (ha : a ∈ M) (hb : b ∈ M) :
    Elementary.map E.j (ZFSet.pair a b) = ZFSet.pair (Elementary.map E.j a) (Elementary.map E.j b) := by
  have hp := E.source.pairCode_mem ha hb
  let ρ : Fin 3 → M := ![⟨_,hp⟩,⟨_,ha⟩,⟨_,hb⟩]
  rw [Elementary.map_val _ hp,Elementary.map_val _ ha,Elementary.map_val _ hb]
  exact (realize_isPair E.target.transitive (E.j ∘ ρ) 0 1 2).1
    ((E.j.map_formula _ ρ).2 ((realize_isPair E.source.transitive ρ 0 1 2).2 rfl))

/-- If p ∈ M, |p| < κ, and j fixes every member of p, then j(p) = p by an enumeration of p. -/
theorem fixed_of_small {p : ZFSet.{u}} (hp : p ∈ M) (hs : size p < κ)
    (hf : ∀ x ∈ p, Elementary.map E.j x = x) : Elementary.map E.j p = p := by
  obtain ⟨o,ho,e,hg⟩ := E.source.wellOrder ⟨_,hp⟩
  let g := graph (fun i : o.1.toSet => i.1) (fun i => (e i).1)
  have hgM : g ∈ M := hg
  have hsize : size o.1 = size p := mk_congr (((equivShrink _).symm.trans e).trans (equivShrink _))
  have hok := mem_of_ordinal_of_size_lt ho (hsize ▸ hs)
  have ho_fix : (E.j o).1 = o.1 := (Elementary.map_val _ o.2).symm.trans (E.fixed _ hok)
  let ρ : Fin 3 → M := ![o,⟨_,hgM⟩,⟨_,hp⟩]
  have heval (i : o.1.toSet) : valueAt g i.1 = (e i).1 := valueAt_graph Subtype.val_injective i
  have H := (realize_coversF E.source.transitive ρ 0 1 2).2 (by
    intro z hz
    let i := e.symm ⟨z,hz⟩
    refine ⟨i.1,i.2,?_⟩
    change z = valueAt g i.1
    rw [heval]; exact (congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)).symm)
  have ht := (realize_coversF E.target.transitive (E.j ∘ ρ) 0 1 2).1 ((E.j.map_formula _ ρ).2 H)
  apply ZFSet.ext; intro z
  constructor
  · intro hz
    rw [Elementary.map_val _ hp] at hz
    obtain ⟨a,ha,hz'⟩ := ht z hz
    change a ∈ (E.j o).1 at ha
    rw [ho_fix] at ha
    let i : o.1.toSet := ⟨a,ha⟩
    have hfixed := E.fixed a ((ordinalSet_isOrdinal κ).mem_trans ha hok)
    have hm := Elementary.map_valueAt E.j E.source.separationReplacement E.target.separationReplacement hgM (E.source.transitive o.2 ha)
    change Elementary.map _ (valueAt g i.1) = _ at hm
    rw [heval,hf _ (e i).2,hfixed,Elementary.map_val _ hgM] at hm
    exact (hz'.trans hm.symm).symm ▸ (e i).2
  · intro hz
    exact hf z hz ▸ E.map_mem hp hz

theorem fixed_condition {p : ZFSet.{u}} (hp : p ∈ ground (ν := ν) (κ := κ)) : Elementary.map E.j p = p := by
  have hv := (mem_carrier.1 hp).2
  apply E.fixed_of_small (E.source.transitive E.ground_mem hp) (hv.small.trans E.lt)
  intro z hz
  obtain ⟨a,ha,_,i,hi,b,hb,rfl⟩ := hv.entry _ hz
  have hi' := (ordinalSet_isOrdinal κ).mem_trans hi E.nu_lt
  have hb' := (ordinalSet_isOrdinal κ).mem_trans hb ha
  have inM := fun x (h : x ∈ ordinalSet κ) => E.source.transitive E.kappa_mem h
  rw [tag,E.map_pair (E.source.pairCode_mem (inM _ ha) (inM _ hi')) (inM _ hb'),
    E.map_pair (inM _ ha) (inM _ hi'),E.fixed _ ha,E.fixed _ hi',E.fixed _ hb']

theorem lower_eq_ground : E.cut.P.carrier = ground (ν := ν) (κ := κ) := by
  apply ZFSet.ext; intro z
  change z ∈ carrier N ν (ordinalSet ν) (ordinalSet κ) ↔ z ∈ carrier univ ν (ordinalSet ν) (ordinalSet κ)
  simp only [mem_carrier,mem_univ,true_and]
  refine ⟨And.right,fun hz => ⟨?_,hz⟩⟩
  have h := mem_carrier.2 (show z ∈ (Set.univ : Set ZFSet.{u}) ∧ Valid ν (ordinalSet ν) (ordinalSet κ) z from ⟨trivial,hz⟩)
  have hM := E.source.transitive E.ground_mem h
  have fixed := (Elementary.map_val _ hM).symm.trans (E.fixed_condition h)
  exact fixed ▸ (E.j ⟨_,hM⟩).2

include E in
theorem ground_mem_target : ground (ν := ν) (κ := κ) ∈ N :=
  E.lower_eq_ground ▸ (E.cut.factors_mem (E.image_ground ▸ (E.j ⟨_,E.ground_mem⟩).2)).1

end Embedding
end
end Levy
