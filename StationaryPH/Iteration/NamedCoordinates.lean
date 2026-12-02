import StationaryPH.Iteration.NamedFilters

namespace Forcing.GenericFilterName
open Set FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {P Q S Y : Type u} [Preorder P] [OrderTop P] [Preorder S] [OrderTop S] {M : Set ZFSet.{u}}
variable {w : P → ZFSet.{u}} {v : Y → ZFSet.{u}} (K : GenericFilterName M w S)

/-- The image of a named generic filter under a function on conditions. -/
def imageName (f : P → Y) (v : Y → ZFSet.{u}) : Name S :=
  SubsetName.toName {i : Y × S | ∃ p, f p = i.1 ∧ K.mem i.2 p} v

private def imageTags (f : P → Y) : SubsetName P Y := {i | f i.2 = i.1}

omit [OrderTop P] in
theorem mem_imageName (f : P → Y) (hv : Function.Injective v) (y : Y) (s : S) :
    (check (v y)).ForcesMem (K.imageName f v) s ↔ ∀ t ≤ s, ∃ u ≤ t, ∃ p, f p = y ∧ K.mem u p := by
  rw [imageName,← SubsetName.forces_iff_mem _ hv]
  exact ⟨fun h t ht => by obtain ⟨u,hu,z,hz,p,he,hm⟩ := h t ht; exact ⟨u,hu,p,he,K.mono hz hm⟩,
    fun h t ht => by obtain ⟨u,hu,p,he,hm⟩ := h t ht; exact ⟨u,hu,u,le_rfl,p,he,hm⟩⟩

theorem imageName_in_model [Small.{u} M] (W : ZFCMinus M) (m : PosetIn M w) (hw : Function.Injective w)
    (f : P → Y) (hf : graph w (v ∘ f) ∈ M) (s : S) : (K.imageName f v).ForcesMem K.model s := by
  let T := imageTags f
  have htags : Threading.tagRelation w v T ∈ M := by
    let z (p : P) := ZFSet.pair (w p) (v (f p))
    have hr : ZFSet.range z ∈ M := hf
    let t := Term.input (W := M) (v := z)
    have h := W.termImage_mem hr (t.second.pair t.first)
    have eq : ZFSet.range (fun p => ZFSet.pair (v (f p)) (w p)) = Threading.tagRelation w v T := by
      ext a
      rw [ZFSet.mem_range,Threading.tagRelation,mem_subsetCode]
      exact ⟨fun ⟨p,hp⟩ => ⟨(f p,p),rfl,hp⟩,fun ⟨⟨y,p⟩,hp,he⟩ => ⟨p,(congrArg (fun t => ZFSet.pair (v t) (w p)) (show f p = y from hp)).trans he⟩⟩
    rw [← eq]; simpa only [z,firstCoord_pair,secondCoord_pair] using h
  have mtag := Threading.code_of_tagRelation W w (m.conditions ⊤) v T htags
  have eq : (K.eval (T.toName v)).ForcesEq (K.imageName f v) s := by
    constructor
    · rintro ⟨⟨⟨y,p⟩,hp⟩,q,hq⟩ t _ ht
      exact ⟨t,le_rfl,⟨(y,q),p,hp,hq⟩,ht,K.eval_check m (v y) t⟩
    · rintro ⟨⟨y,q⟩,p,hp,hq⟩ t _ ht
      exact ⟨t,le_rfl,⟨⟨(y,p),hp⟩,q,hq⟩,ht,K.eval_check m (v y) t⟩
  exact Name.forcesMem_congr eq (Name.forcesEq_refl _ _) (K.mem_model W m hw ⟨_,mtag⟩ s)

/-- A projection with the lifting property gives the name for the projected generic. -/
def projection (w : P → ZFSet.{u}) (M : Set ZFSet.{u}) (π : S → P) (hm : Monotone π)
    (lift : ∀ s p, p ≤ π s → ∃ t ≤ s, π t ≤ p) : GenericFilterName M w S where
  mem s p := π s ≤ p
  mono h ht := (hm h).trans ht
  up h ht := ht.trans h
  directed h h' := ⟨_,le_rfl,_,h,h',le_rfl⟩
  meets D _ hd s := by
    obtain ⟨p,hp,hD⟩ := hd (π s)
    obtain ⟨t,ht,hq⟩ := lift s p hp
    exact ⟨t,ht,p,hD,hq⟩

end
end Forcing.GenericFilterName

namespace Threading.Material
open Set Forcing
universe u
variable {T C Q : Type u} [Preorder T] [Preorder C] [Preorder Q]

def namedThread (M : Set ZFSet.{u}) (w : T → ZFSet.{u}) : GenericFilterName M w ((T × C) × Q) :=
  .projection w M (fun s => s.1.1) (fun _ _ h => h.1.1) (fun s p h => ⟨((p,s.1.2),s.2),⟨⟨h,le_rfl⟩,le_rfl⟩,le_rfl⟩)

def namedCollapse (M : Set ZFSet.{u}) (w : C → ZFSet.{u}) : GenericFilterName M w ((T × C) × Q) :=
  .projection w M (fun s => s.1.2) (fun _ _ h => h.1.2) (fun s p h => ⟨((s.1.1,p),s.2),⟨⟨le_rfl,h⟩,le_rfl⟩,le_rfl⟩)

def namedTail (M : Set ZFSet.{u}) (w : Q → ZFSet.{u}) : GenericFilterName M w ((T × C) × Q) :=
  .projection w M (fun s => s.2) (fun _ _ h => h.2) (fun s p h => ⟨(s.1,p),⟨le_rfl,h⟩,le_rfl⟩)

end Threading.Material

namespace Levy.Embedding
open Set Cardinal Forcing
universe u
variable {ν κ : Cardinal.{u}} {M N : Set ZFSet.{u}} [Small.{u} N] (E : Embedding ν κ M N)
variable {S : Type u} [Preorder S] [OrderTop S]

/-- The κ-coordinate of the named j(P)-generic is forced to be in N[K]. -/
theorem named_coordinate_mem (K : GenericFilterName N E.cut.R.code S) (s : S) :
    (K.imageName E.projectCoordinate E.tailCut.P.code).ForcesMem K.model s :=
  K.imageName_in_model E.target E.targetR E.cut.R.code_injective _ E.coordinate_graph s

end Levy.Embedding
