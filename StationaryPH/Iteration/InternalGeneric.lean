import StationaryPH.Iteration.SecondGeneric

namespace Forcing.ForcedEmbedding
open Set SetFormula
universe u
noncomputable section
variable {Q : Type u} [Preorder Q] [OrderTop Q] {κ : Cardinal.{u}} {W : Set ZFSet.{u}}

/-- A name for a generic filter over the target, in a poset ordered by reverse inclusion. -/
structure GenericName (j : ForcedEmbedding W κ Q ⊤) (D : j.T) (H : Name Q) : Prop where
  subset : H.ForcesSubset D.1 ⊤
  inhabited : ∃ b : Name Q, b.ForcesMem H ⊤
  up : ∀ {x y : Name Q} {q : Q}, x.ForcesMem H q → y.ForcesMem D.1 q → y.ForcesSubset x q → y.ForcesMem H q
  dir : ∀ {x y : Name Q} {q : Q}, x.ForcesMem H q → y.ForcesMem H q → ∀ p ≤ q, ∃ r ≤ p,
    ∃ b : Name Q, b.ForcesMem H r ∧ x.ForcesSubset b r ∧ y.ForcesSubset b r
  meets : ∀ (U : j.T) (q : Q), Holds j.T (denseSubset (0 : Fin 2) 1) ![D,U] q →
    ∀ p ≤ q, ∃ t ≤ p, ∃ b : Name Q, b.ForcesMem H t ∧ b.ForcesMem U.1 t

end
end Forcing.ForcedEmbedding

namespace Forcing.NameIteration
open SetFormula
universe u
noncomputable section
variable {S : Type u} [Preorder S] [OrderTop S] {κ : Cardinal.{u}} {W : Set ZFSet.{u}}
variable (j : ForcedEmbedding W κ S ⊤) (D : j.T) (m : Name S)

theorem genericName_secondFilter (hm : m.ForcesMem D.1 ⊤) :
    ((firstProjection D.1 m).embedding j).GenericName ((firstProjection D.1 m).inModel D) (secondFilter D.1 m) where
  subset := secondFilter_subset D.1 m ⊤
  inhabited := ⟨(firstProjection D.1 m).name m,secondFilter_mem_of_master D.1 m hm (Name.forcesSubset_refl _ _)⟩
  up := secondFilter_up D.1 m
  dir := secondFilter_dir D.1 m hm
  meets := secondFilter_generic j D m hm

/-- The projected embedding maps each member of the ground filter into H. -/
theorem image_mem_secondFilter (d : W) (m : Name S) {p : W} (hp : p.1 ∈ d.1)
    (master : (j.image p).1.ForcesSubset m ⊤) :
    (((firstProjection (j.image d).1 m).embedding j).image p).1.ForcesMem (secondFilter (j.image d).1 m) ⊤ := by
  have h : (j.image p).1.ForcesMem (j.image d).1 ⊤ :=
    j.elementary (isMem (0 : Fin 2) 1) ![p,d] ((realize_isMem _ _ _).2 hp)
  exact secondFilter_mem_of_master _ _ h master

end
end Forcing.NameIteration
