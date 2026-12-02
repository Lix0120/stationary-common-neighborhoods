import StationaryPH.Forcing.SeedComplete
import StationaryPH.UltrapowerCollapse

namespace Forcing.SeedSystem
open Set Cardinal Extraction Extraction.InternalSets
universe u v
noncomputable section

/-- Lemma 5.3(3) for a lift extending the ground normal ultrapower. -/
theorem principal_in_range_of_ultrapower {κ : Cardinal.{u}} {M W : Set ZFSet.{u}}
    {L : Type v} {P Q R : Type u} [Preorder P] [OrderTop P] [Preorder Q] [OrderTop Q] [Preorder R]
    (S : SeedSystem κ W L Q) (hM : SeparationReplacement M) (hMW : M ⊆ W)
    (hK : ZFSet.range (vertex κ) ∈ M) {U : NormalMUltrafilter M (vertex κ)} (N : TransitiveUltrapower U)
    (extendsGround : ∀ (l : L) (x : ZFSet.{u}) (hx : x ∈ M), (S.lifts l).map x = N.j hM hK x hx)
    (vP : P → ZFSet.{u}) (hP : Function.Injective vP) (hposet : ZFSet.range vP ∈ M)
    (vR : R → ZFSet.{u}) (hR : Function.Injective vR)
    (himage : ZFSet.range vR = N.j hM hK (ZFSet.range vP) hposet) (π : R ≃o P × Q)
    (G : Set P) (ht : ⊤ ∈ G) (hG : subsetCode vP G ∈ W) (hsep : Separative Q)
    (hliftG : ∀ l, (S.lifts l).map (subsetCode vP G) =
      subsetCode vR {r | (π r).1 ∈ G ∧ (π r).2 ∈ S.generics.filter l}) :
    ∀ q : Q, ∃ a : subsets S.ops S.carrier_mem, S.seedValue a = iota q := by
  apply S.principal_in_range vP hP vR hR π G ht hG hsep hliftG
  intro q
  let r := π.symm (⊤,q)
  obtain ⟨f,hf,he⟩ := N.represent_mem hM hK vP ⊤ hposet (himage ▸ ZFSet.mem_range.2 ⟨r,rfl⟩)
  exact ⟨f,hMW hf,fun l => (congrArg (fun z => valueAt z (kappaSet κ)) (extendsGround l _ hf)).trans he⟩

end
end Forcing.SeedSystem
