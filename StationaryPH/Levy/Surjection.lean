import StationaryPH.Levy.Separative
import StationaryPH.Forcing.ExtensionAxioms

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {ν : Cardinal.{u}} {l h : ZFSet.{u}}

private theorem tag_injective {a i b a' i' b' : ZFSet.{u}} (e : tag a i b = tag a' i' b') :
    a = a' ∧ i = i' ∧ b = b' := by
  obtain ⟨e,hb⟩ := ZFSet.pair_inj.1 e
  exact ⟨(ZFSet.pair_inj.1 e).1,(ZFSet.pair_inj.1 e).2,hb⟩

private theorem freshIndex {p a : ZFSet.{u}} (hsmall : size p < ν) :
    ∃ i ∈ ordinalSet ν, ∀ b, tag a i b ∉ p := by
  by_contra! H
  have pick (j : ν.ord.toType) := H (ordinalValue j) (ZFSet.mem_range.2 ⟨j,rfl⟩)
  choose b hb using pick
  let e (j : ν.ord.toType) : p.toSet := ⟨_,hb j⟩
  have hi : Function.Injective e := fun _ _ he =>
    ordinalValue_injective (tag_injective (congrArg Subtype.val he)).2.1
  exact (not_le_of_gt hsmall) ((mk_ord_toType ν).symm.trans_le
    (mk_le_of_injective ((equivShrink _).injective.comp hi)))

variable (m : ZFCMinus M) (hinf : ℵ₀ ≤ ν)
local notation "D" => collapse m ν (aleph0_pos.trans_le hinf) l h

private theorem extend_at (p : (D).Condition) {a i b : ZFSet.{u}} (ha : a ∈ h) (hl : a ∉ l)
    (hi : i ∈ ordinalSet ν) (hb : b ∈ a) (ham : a ∈ M) (him : i ∈ M) (hf : ∀ y, tag a i y ∉ (D).code p) :
    ∃ q ≤ p, tag a i b ∈ (D).code q := by
  have hp := mem_carrier.1 ((D).code_mem p)
  have ht := m.pairCode_mem (m.pairCode_mem ham him) (m.transitive ham hb)
  let x := insert (tag a i b) ((D).code p)
  have hx : x ∈ (D).carrier :=
    mem_carrier.2 ⟨m.insert_mem ht hp.1,hp.2.insert_entry hinf ha hl hi hb hf⟩
  let q := (D).ofMem x hx
  have he : (D).code q = x := (D).code_ofMem _ _
  exact ⟨q,fun _ hz => he ▸ ZFSet.mem_insert_of_mem _ hz,he ▸ ZFSet.mem_insert _ _⟩

include m in
/-- Genericity for the conditions containing an entry in the ground set S. -/
private theorem meet_entries (P : Poset.{u}) (hP : P.carrier ∈ M) {G : Set P.Condition}
    (gen : GenericOver M P.code G) (S : ZFSet.{u}) (hS : S ∈ M)
    (hd : ∀ p : P.Condition, ∃ q ≤ p, ∃ z ∈ P.code q, z ∈ S) :
    ∃ q ∈ G, ∃ z ∈ P.code q, z ∈ S := by
  let T := {q : P.Condition | ∃ z ∈ P.code q, z ∈ S}
  let pred (q : ZFSet.{u}) := ∃ z ∈ q, z ∈ S
  have he : subsetCode P.code T = P.carrier.sep pred := by
    apply ZFSet.ext; intro x
    rw [mem_subsetCode,ZFSet.mem_sep]
    exact ⟨fun ⟨q,hq,eq⟩ => eq ▸ ⟨P.code_mem q,hq⟩,fun ⟨hx,hq⟩ =>
      ⟨P.ofMem x hx,by simpa [T,pred] using hq,P.code_ofMem _ _⟩⟩
  have hm : subsetCode P.code T ∈ M := by
    rw [he]
    apply m.sep_mem m.transitive (exIn (Sum.inl ()) fun j z => isMem z (j (Sum.inr ())))
      (fun _ => ⟨S,hS⟩) hP pred
    intro z _
    simp only [realize_exIn m.transitive,realize_isMem,extend,Sum.elim_inl,Sum.elim_inr,pred,exists_prop]
  obtain ⟨q,hq,hw⟩ := gen.meets T hm hd
  exact ⟨q,hq,hw⟩

/-- The generic collapse gives a surjection from ν onto each nonempty a in [l,h).
The graph of the surjection is in the generic extension. -/
theorem genericSurjection (hP : (D).carrier ∈ M) (hd : ordinalSet ν ∈ M) (hh : h ∈ M)
    {G : Set (D).Condition} (gen : GenericOver M (D).code G) {a : ZFSet.{u}}
    (ha : a ∈ h) (hl : a ∉ l) (hne : ∃ b, b ∈ a) :
    ∃ r ∈ extension M (D).code G, r ⊆ ZFSet.prod (ordinalSet ν) a ∧ Functional r ∧
      (∀ i ∈ ordinalSet ν, ∃ b ∈ a, ZFSet.pair i b ∈ r) ∧
      (∀ b ∈ a, ∃ i ∈ ordinalSet ν, ZFSet.pair i b ∈ r) := by
  have ham := m.transitive hh ha
  let uG := ZFSet.sUnion (subsetCode (D).code G)
  have hu (z : ZFSet.{u}) : z ∈ uG ↔ ∃ q ∈ G, z ∈ (D).code q := by
    rw [ZFSet.mem_sUnion]
    exact ⟨fun ⟨x,hx,hz⟩ => by obtain ⟨q,hq,rfl⟩ := mem_subsetCode.1 hx; exact ⟨q,hq,hz⟩,
      fun ⟨q,hq,hz⟩ => ⟨_,mem_subsetCode.2 ⟨q,hq,rfl⟩,hz⟩⟩
  have poset := (D).posetIn m hP
  have model := poset.extension_zfc m (D).code_injective gen
  have ht := SetFormula.GenericOver.top_mem gen poset
  have ground {x : ZFSet.{u}} (hx : x ∈ M) : x ∈ extension M (D).code G :=
    ⟨check x,m.checkCode_mem _ (poset.conditions ⊤) hx,val_check ht x⟩
  have hg : uG ∈ extension M (D).code G := model.union_mem
    ⟨genericTags.toName (D).code,m.genericCode_mem _ (poset.conditions ⊤) poset.carrier,val_generic _ _ ht⟩
  let r := (ZFSet.prod (ordinalSet ν) a).sep fun z => tag a (firstCoord z) (secondCoord z) ∈ uG
  let v := prodCode (groundElement (ordinalSet ν)) (groundElement a)
  have hv : ZFSet.range v = ZFSet.prod (ordinalSet ν) a := by
    simp only [v,range_prodCode,range_groundElement]
  have hr : r ∈ extension M (D).code G := by
    let T := {j | tag a (firstCoord (v j)) (secondCoord (v j)) ∈ uG}
    have e : r = subsetCode v T := by
      apply ZFSet.ext; intro z; rw [ZFSet.mem_sep,← hv,ZFSet.mem_range,mem_subsetCode]
      exact ⟨fun ⟨⟨j,eq⟩,hz⟩ => ⟨j,by simpa only [T,Set.mem_setOf_eq,eq] using hz,eq⟩,
        fun ⟨j,hj,eq⟩ => eq ▸ ⟨⟨j,rfl⟩,hj⟩⟩
    rw [e]
    exact model.separationReplacement.sep_mem (hv.symm ▸ model.prod_mem (ground hd) (ground ham))
      (.pair (.pair (.param (ground ham)) (.first .input)) (.second .input)) (.param hg)
  have edge (i b : ZFSet.{u}) : ZFSet.pair i b ∈ r ↔
      (i ∈ ordinalSet ν ∧ b ∈ a) ∧ ∃ q ∈ G, tag a i b ∈ (D).code q := by
    simp only [r,ZFSet.mem_sep,ZFSet.pair_mem_prod,firstCoord_pair,secondCoord_pair,hu]
  refine ⟨r,hr,fun _ hz => (ZFSet.mem_sep.1 hz).1,?_,?_,?_⟩
  · intro i b c hb hc
    obtain ⟨p,hp,hb⟩ := ((edge _ _).1 hb).2
    obtain ⟨q,hq,hc⟩ := ((edge _ _).1 hc).2
    obtain ⟨s,_,hsp,hsq⟩ := gen.dir p hp q hq
    exact (mem_carrier.1 ((D).code_mem s)).2.functional _ _ _ (hsp hb) (hsq hc)
  · intro i hi
    let S := ZFSet.range fun j => tag a i (groundElement a j)
    have him := m.transitive hd hi
    have hS : S ∈ M := m.termImage_mem (v := groundElement a) ((range_groundElement a).symm ▸ ham)
      (.pair (.pair (.param ham) (.param him)) .input)
    obtain ⟨q,hq,z,hz,hs⟩ := meet_entries m (D) hP gen S hS (by
      intro p
      by_cases hex : ∃ y, tag a i y ∈ (D).code p
      · obtain ⟨b,hb⟩ := hex
        obtain ⟨a',_,_,i',_,b',hb',e⟩ := (mem_carrier.1 ((D).code_mem p)).2.entry _ hb
        obtain ⟨rfl,rfl,rfl⟩ := tag_injective e
        exact ⟨p,le_rfl,_,hb,ZFSet.mem_range.2 ⟨equivShrink _ ⟨b,hb'⟩,by simp [groundElement]⟩⟩
      · obtain ⟨b,hb⟩ := hne
        obtain ⟨q,hqp,he⟩ := extend_at m hinf p ha hl hi hb ham him (not_exists.1 hex)
        exact ⟨q,hqp,_,he,ZFSet.mem_range.2 ⟨equivShrink _ ⟨b,hb⟩,by simp [groundElement]⟩⟩)
    obtain ⟨j,rfl⟩ := ZFSet.mem_range.1 hs
    have hb := ((equivShrink a.toSet).symm j).2
    exact ⟨_,hb,(edge _ _).2 ⟨⟨hi,hb⟩,q,hq,hz⟩⟩
  · intro b hb
    let S := ZFSet.range fun j => tag a (groundElement (ordinalSet ν) j) b
    have hS : S ∈ M := m.termImage_mem (v := groundElement (ordinalSet ν)) ((range_groundElement _).symm ▸ hd)
      (.pair (.pair (.param ham) .input) (.param (m.transitive ham hb)))
    obtain ⟨q,hq,z,hz,hs⟩ := meet_entries m (D) hP gen S hS (by
      intro p
      obtain ⟨i,hi,hf⟩ := freshIndex (a := a) (mem_carrier.1 ((D).code_mem p)).2.small
      obtain ⟨q,hqp,he⟩ := extend_at m hinf p ha hl hi hb ham (m.transitive hd hi) hf
      exact ⟨q,hqp,_,he,ZFSet.mem_range.2 ⟨equivShrink _ ⟨i,hi⟩,by simp [groundElement]⟩⟩)
    obtain ⟨j,rfl⟩ := ZFSet.mem_range.1 hs
    have hi := ((equivShrink (ordinalSet ν).toSet).symm j).2
    exact ⟨_,hi,(edge _ _).2 ⟨⟨hi,hb⟩,q,hq,hz⟩⟩

end
end Levy
