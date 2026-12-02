import StationaryPH.Forcing.ExtensionAxioms
import StationaryPH.Forcing.ProductNameCodes
import StationaryPH.Forcing.Evaluation

namespace Forcing
open Set SetFormula
universe u
variable {P : Type u} [Preorder P] [OrderTop P] {M : Set ZFSet.{u}} {w : P → ZFSet.{u}} {G : Set P}

theorem ground_subset_extension (modM : ZFCMinus M) (htop : w ⊤ ∈ M) (ht : ⊤ ∈ G) :
    M ⊆ extension M w G := fun a ha => ⟨check a,modM.checkCode_mem w htop ha,val_check ht a⟩

end Forcing

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {P : Type u} [Preorder P] [OrderTop P] {M : Set ZFSet.{u}} {w : P → ZFSet.{u}} {G : Set P}

omit [Preorder P] [OrderTop P] in
private theorem child_in_family (a : Name P) (i : a.index) {D : ZFSet.{u}}
    (hD : IsNameFamily D (ZFSet.range w)) (ha : a.code w ∈ D) : (a.child i).code w ∈ D := by
  obtain ⟨b,hb,q,_,he⟩ := hD _ ha _ (a.pair_mem_code w i)
  exact (ZFSet.pair_inj.1 he).1.symm ▸ hb

/-- ZF⁻ with Collection holds in the generic extension. -/
theorem PosetIn.extension_zf (m : PosetIn M w) (modM : ZFCMinus M) (hw : Function.Injective w)
    (gen : GenericOver M w G) : ZFMinus (extension M w G) := by
  let V := extension M w G
  have ht := GenericOver.top_mem gen m
  have ground := ground_subset_extension modM (m.conditions ⊤) ht
  have trans : Transitive V := fun h => extension_transitive M w G modM.transitive h
  have sep := m.extension_separation modM hw gen
  refine { toSeparation := sep, toCollection := m.extension_collection modM hw gen,
           transitive := trans, empty_mem := ground modM.empty_mem, infinity := ground modM.infinity,
           pair_mem := ?_, union_mem := ?_ }
  · rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    refine ⟨Name.unorderedPair a b,?_,Name.val_unorderedPair a b ht⟩
    rw [Name.unorderedPair_code]
    exact modM.pair_mem (modM.pairCode_mem ha (m.conditions ⊤)) (modM.pairCode_mem hb (m.conditions ⊤))
  · intro A hA
    obtain ⟨a,ha,rfl⟩ := hA
    obtain ⟨D,had,hD⟩ := modM.nameFamily w m.carrier a ha
    obtain ⟨B,hB⟩ := nameValues_mem modM m hw ht D (fun _ hz => exists_code_of_nameFamily w hD hz)
    let φ : Fml (Unit ⊕ Unit) := exIn (Sum.inr ()) fun i y => isMem (i (Sum.inl ())) y
    have hx (z) : z ∈ ZFSet.sUnion (a.val G) → z ∈ B.1 := by
      rintro hz
      obtain ⟨y,hy,hz⟩ := ZFSet.mem_sUnion.1 hz
      obtain ⟨i,_,rfl⟩ := (a.mem_val_iff_tag G y).1 hy
      obtain ⟨j,_,rfl⟩ := ((a.child i).mem_val_iff_tag G z).1 hz
      exact hB _ (child_in_family _ j hD (child_in_family a i hD had))
    have H := sep.sep_mem trans φ (fun _ => (⟨a.val G,a,ha,rfl⟩ : V)) B.2
      (fun z => z ∈ ZFSet.sUnion (a.val G)) (by
        intro z _
        simp only [φ,realize_exIn trans,realize_isMem,extend,Sum.elim_inl,Sum.elim_inr,ZFSet.mem_sUnion,exists_prop])
    have he : B.1.sep (fun z => z ∈ ZFSet.sUnion (a.val G)) = ZFSet.sUnion (a.val G) := by
      apply ZFSet.ext; intro z; rw [ZFSet.mem_sep]; exact ⟨And.right,fun h => ⟨hx z h,h⟩⟩
    exact he ▸ H

end
end Forcing.SetFormula
