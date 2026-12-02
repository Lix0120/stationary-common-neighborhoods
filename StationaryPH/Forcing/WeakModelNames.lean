import StationaryPH.Forcing.LiftGeneric
import StationaryPH.Forcing.ModelOperations
import StationaryPH.Forcing.ModelChoice

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {M N : Set ZFSet.{u}} {P R : Type u}

private theorem family_union {C V : ZFSet.{u}} (H : ∀ g ∈ C, IsNameFamily g V) :
    IsNameFamily (ZFSet.sUnion C) V := by
  intro z hz p hp
  obtain ⟨D,hD,hz⟩ := ZFSet.mem_sUnion.1 hz
  obtain ⟨a,ha,q,hq,eqn⟩ := H D hD z hz p hp
  exact ⟨a,ZFSet.mem_sUnion_of_mem ha hD,q,hq,eqn⟩

/-- The subnames of an internal name are in an internal name family, by Collection. -/
theorem ZFCMinus.nameFamily (M₀ : ZFCMinus M) (w : P → ZFSet.{u}) (hv : ZFSet.range w ∈ M)
    (τ : Name P) (hτ : τ.code w ∈ M) : ∃ D : M, τ.code w ∈ D.1 ∧ IsNameFamily D.1 (ZFSet.range w) := by
  let V : M := ⟨ZFSet.range w,hv⟩
  induction τ with
  | mk I c t ih =>
    let z := (Name.mk I c t).code w
    let φ : Fml (Unit ⊕ (Unit ⊕ Unit)) :=
      isNameFamily (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr ())) ⊓
      exIn (Sum.inr (Sum.inl ())) fun i a => exIn (i (Sum.inr (Sum.inr ()))) fun j q => isPair (j (i (Sum.inl ()))) (j a) q
    let rel (p D : M) := IsNameFamily D.1 V.1 ∧ ∃ b ∈ D.1, ∃ q ∈ V.1, p.1 = ZFSet.pair b q
    have H (p D : M) : φ.Realize (relationEnv p D (fun _ => V)) ↔ rel p D := by
      simp only [φ,rel,Language.Formula.realize_inf,realize_isNameFamily M₀.transitive,
        realize_exIn M₀.transitive,realize_isPair M₀.transitive,relationEnv,extend,Sum.elim_inl,Sum.elim_inr,exists_prop]
    obtain ⟨C,hC,hgood⟩ := strong_collection M₀.transitive M₀.toSeparation M₀.toCollection φ
      (fun _ => V) ⟨z,hτ⟩ rel H (fun p hp => by
        obtain ⟨i,hi⟩ := ZFSet.mem_range.1 hp
        have htag : ZFSet.pair ((c i).code w) (w (t i)) ∈ z := ZFSet.mem_range.2 ⟨i,rfl⟩
        obtain ⟨D,hc,hD⟩ := ih i ((coordinates_mem M₀.transitive hτ htag).1)
        exact ⟨D,hD,_,hc,_,ZFSet.mem_range.2 ⟨t i,rfl⟩,hi.symm⟩)
    let d := ZFSet.sUnion C.1
    have hu : IsNameFamily d V.1 := family_union (fun g hg => by
      obtain ⟨_,_,H⟩ := hgood ⟨g,M₀.transitive C.2 hg⟩ hg
      exact H.1)
    refine ⟨⟨insert z d,M₀.insert_mem hτ (M₀.union_mem C.2)⟩,ZFSet.mem_insert_iff.2 (Or.inl rfl),?_⟩
    intro a ha p hp
    rcases ZFSet.mem_insert_iff.1 ha with rfl | h
    · obtain ⟨D,hD,_,b,hb,q,hq,he⟩ := hC ⟨p,M₀.transitive hτ hp⟩ hp
      exact ⟨b,ZFSet.mem_insert_iff.2 (Or.inr (ZFSet.mem_sUnion_of_mem hb hD)),q,hq,he⟩
    · obtain ⟨b,hb,q,hq,he⟩ := hu a h p hp
      exact ⟨b,ZFSet.mem_insert_iff.2 (Or.inr hb),q,hq,he⟩

namespace PosetIn
variable [Preorder P] {w : P → ZFSet.{u}} {v : R → ZFSet.{u}}
    (m : PosetIn M w) (j : M ↪ₑ[setLanguage] N) (hM : ZFCMinus M) (hN : Transitive N)
    (hcarrier : (j ⟨ZFSet.range w,m.carrier⟩).val = ZFSet.range v)

include hM hN hcarrier in
theorem image_is_name_of_collection (a : internalNames M w) :
    ∃ b : internalNames N v, b.1.code v = (j ⟨a.1.code w,a.2⟩).1 := by
  obtain ⟨d,ha,hf⟩ := hM.nameFamily w m.carrier a.1 a.2
  let ρ := (fun t : Bool => if t then (⟨_,m.carrier⟩ : M) else d)
  have h := (j.map_formula (isNameFamily false true) ρ).2 ((realize_isNameFamily hM.transitive ρ false true).2 hf)
  have hF : IsNameFamily (j d).1 (ZFSet.range v) := hcarrier ▸ (realize_isNameFamily hN _ false true).1 h
  let η := (fun t : Bool => if t then d else (⟨_,a.2⟩ : M))
  have he := (realize_isMem (j ∘ η) false true).1 ((j.map_formula _ η).2 ((realize_isMem η false true).2 ha))
  obtain ⟨b,hb⟩ := exists_code_of_nameFamily v hF he
  have bw : b.code v ∈ N := hb.symm ▸ ((j ∘ η) false).2
  exact ⟨⟨b,bw⟩,hb⟩

end PosetIn
end
end Forcing.SetFormula
