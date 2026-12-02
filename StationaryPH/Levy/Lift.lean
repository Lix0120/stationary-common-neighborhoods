import StationaryPH.Levy.Embedding
import StationaryPH.Levy.Closure
import StationaryPH.Forcing.BooleanLift

namespace Levy.Embedding
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {ν κ : Cardinal.{u}} {M N : Set ZFSet.{u}} (E : Embedding ν κ M N)

theorem sourceP : PosetIn M E.cut.P.code :=
  E.cut.P.posetIn E.source (E.lower_eq_ground.symm ▸ E.ground_mem)
theorem targetR : PosetIn N E.cut.R.code :=
  E.cut.R.posetIn E.target (E.image_ground ▸ (E.j ⟨_,E.ground_mem⟩).2)
theorem targetP : PosetIn N E.cut.P.code :=
  E.cut.P.posetIn E.target (E.lower_eq_ground.symm ▸ E.ground_mem_target)
theorem targetQ : PosetIn N E.cut.Q.code :=
  E.cut.Q.posetIn E.target (E.cut.factors_mem (E.image_ground ▸ (E.j ⟨_,E.ground_mem⟩).2)).2

theorem image_carrier : (E.j ⟨_,E.sourceP.carrier⟩).1 = ZFSet.range E.cut.R.code := by
  have e : (⟨_,E.sourceP.carrier⟩ : M) = ⟨_,E.ground_mem⟩ := Subtype.ext (E.cut.P.range_code.trans E.lower_eq_ground)
  rw [e,E.image_ground,E.cut.R.range_code]

private def definesOrder {α : Type} (c o : α) : Fml α :=
  allSets fun i z => (isMem z (i o)).iff (Poset.orderPairF z (i c))

private theorem realize_definesOrder {T : Set ZFSet.{u}} (modT : ZFCMinus T) {α : Type} (ρ : α → T) (c o : α) :
    (definesOrder c o).Realize ρ ↔
      ∀ z : T, z.1 ∈ (ρ o).1 ↔ ∃ a ∈ (ρ c).1, ∃ b ∈ (ρ c).1, z.1 = ZFSet.pair a b ∧ b ⊆ a := by
  simp only [definesOrder,realize_allSets,Language.Formula.realize_iff,realize_isMem,
    Poset.realize_orderPairF modT,extend,Sum.elim_inl,Sum.elim_inr]

theorem image_order : (E.j ⟨_,E.sourceP.order⟩).1 = orderCode E.cut.R.code := by
  let ρ : Fin 2 → M := ![⟨_,E.sourceP.carrier⟩,⟨_,E.sourceP.order⟩]
  have h := (realize_definesOrder E.source ρ 0 1).2 (by
    intro z; change z.1 ∈ orderCode E.cut.P.code ↔ ∃ a ∈ ZFSet.range E.cut.P.code, ∃ b ∈ ZFSet.range E.cut.P.code, _
    rw [E.cut.P.range_code]; exact E.cut.P.mem_orderCode _)
  have ht := (realize_definesOrder E.target (E.j ∘ ρ) 0 1).1 ((E.j.map_formula _ ρ).2 h)
  apply ext_on (fun _ hz => E.target.transitive (E.j ⟨_,E.sourceP.order⟩).2 hz)
    (fun _ hz => E.target.transitive E.targetR.order hz)
  intro z
  have H := ht z
  change z.1 ∈ (E.j ⟨_,E.sourceP.order⟩).1 ↔
    ∃ a ∈ (E.j ⟨_,E.sourceP.carrier⟩).1, ∃ b ∈ (E.j ⟨_,E.sourceP.carrier⟩).1, _ at H
  rw [E.image_carrier,E.cut.R.range_code] at H
  exact H.trans (E.cut.R.mem_orderCode _).symm

/-- Under the restriction isomorphism j(p) has coordinates (p,∅). -/
theorem image_condition (p : E.cut.P.Condition) :
    (E.j ⟨_,E.sourceP.conditions p⟩).1 = E.cut.R.code (E.cut.iso.symm (p,⊤)) := by
  have h := E.fixed_condition (E.lower_eq_ground ▸ E.cut.P.code_mem p)
  rw [← Elementary.map_val _ (E.sourceP.conditions p),h]
  change _ = E.cut.R.code (E.cut.join (p,⊤))
  rw [E.cut.code_join,E.cut.Q.code_top]; apply ZFSet.ext; intro z; simp [ZFSet.mem_union]

def booleanLift {G : Set E.cut.P.Condition} (gM : GenericOver M E.cut.P.code G)
    (gN : GenericOver N E.cut.P.code G) :
    BooleanLift κ M N E.cut.P.Condition E.cut.Q.Condition E.cut.R.Condition where
  model := E.target
  w := E.cut.P.code
  v := E.cut.Q.code
  r := E.cut.R.code
  hw := E.cut.P.code_injective
  hv := E.cut.Q.code_injective
  hr := E.cut.R.code_injective
  pP := E.targetP
  pQ := E.targetQ
  pR := E.targetR
  π := E.cut.iso
  iso_mem := E.cut.iso_graph_mem (E.image_ground ▸ (E.j ⟨_,E.ground_mem⟩).2)
  G := G
  generic := gN
  ground := E.source
  poset := E.sourceP
  groundGeneric := gM
  j := E.j
  carrier_eq := E.image_carrier
  order_eq := E.image_order
  condition_eq := E.image_condition
  kappa_mem := by change subsetCode (vertex κ) Set.univ ∈ M; rw [← range_eq_subsetCode]; exact E.kappa_mem
  fixed a ha := (Elementary.map_val E.j ha).symm.trans (E.fixed _ (ZFSet.mem_range.2 ⟨a,rfl⟩))
  moved := by
    have aux (x : ZFSet.{u}) (he : ordinalSet κ = x) : ∀ hx : x ∈ M, x ∈ (E.j ⟨x,hx⟩).1 := by
      subst x; exact fun _ => E.moved
    exact aux _ (range_eq_subsetCode (vertex κ)) _


abbrev productFilter (G : Set E.cut.P.Condition) (H : Set E.cut.Q.Condition) :=
  {r : E.cut.R.Condition | (E.cut.iso r).1 ∈ G ∧ (E.cut.iso r).2 ∈ H}

theorem productGeneric {G : Set E.cut.P.Condition} {H : Set E.cut.Q.Condition}
    (gN : GenericOver N E.cut.P.code G) (h : GenericOver (extension N E.cut.P.code G) E.cut.Q.code H) :
    GenericOver N E.cut.R.code (E.productFilter G H) :=
  gN.product E.target E.targetP E.targetQ E.cut.P.code_injective E.cut.Q.code_injective E.cut.R.code_injective
    E.cut.iso (E.cut.iso_graph_mem (E.image_ground ▸ (E.j ⟨_,E.ground_mem⟩).2)) h
    (E.targetP.extension_zfc E.target E.cut.P.code_injective gN).separationReplacement

/-- Equation (3.4), including the value on every ground name. -/
def lift {G : Set E.cut.P.Condition} {H : Set E.cut.Q.Condition}
    (gM : GenericOver M E.cut.P.code G) (gN : GenericOver N E.cut.P.code G)
    (h : GenericOver (extension N E.cut.P.code G) E.cut.Q.code H) :
    GenericLift E.j E.cut.P.code E.cut.R.code G (E.productFilter G H) := by
  have sub := ground_subset_extension E.target (E.targetP.conditions ⊤) (gN.top_mem E.targetP)
  have tail : PosetIn (extension N E.cut.P.code G) E.cut.Q.code :=
    ⟨fun q => sub (E.targetQ.conditions q),sub E.targetQ.carrier,sub E.targetQ.order⟩
  apply GenericLift.ofGenerics E.sourceP E.targetR E.j E.source E.target E.image_carrier
    (fun p => E.cut.iso.symm (p,⊤)) E.image_condition E.image_order E.cut.P.code_injective E.cut.R.code_injective
    gM (E.productGeneric gN h)
  intro p hp
  change (E.cut.iso (E.cut.iso.symm (p,⊤))).1 ∈ G ∧ (E.cut.iso (E.cut.iso.symm (p,⊤))).2 ∈ H
  rw [E.cut.iso.apply_symm_apply]; exact ⟨hp,h.top_mem tail⟩

end
end Levy.Embedding
