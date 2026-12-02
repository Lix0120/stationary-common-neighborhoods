import StationaryPH.Forcing.IndexNames

namespace Forcing.ProductLift
open Set Cardinal FirstOrder Extraction Extraction.InternalSets SetFormula
universe u v
noncomputable section
variable {κ : Cardinal.{u}} {M N : Set ZFSet.{u}} {L : Type v} {P Q R : Type u}
    [Preorder P] [OrderTop P] [Preorder Q] [OrderTop Q] [Preorder R] [OrderTop R] (D : ProductLift κ M N L P Q R)

/-- The internal tail poset and its generic filters over N[G]. -/
structure Tail (v : Q → ZFSet.{u}) where
  model : ZFCMinus (extension N D.w D.G)
  poset : PosetIn (extension N D.w D.G) v
  groundTop : D.w ⊤ ∈ N
  injective : Function.Injective D.r
  graph_mem : graph D.r (prodCode D.w v ∘ D.π) ∈ N
  generic : ∀ l, FormulaGeneric (internalNames (extension N D.w D.G) v) (D.tail.filter l)

namespace Tail
variable {D} {v : Q → ZFSet.{u}} (T : D.Tail v)
include T

private theorem kappa : kappaSet κ ∈ extension N D.w D.G := by
  have h := D.target.transitive (D.j ⟨_,D.kappa_mem⟩).2 D.moved
  exact ⟨check _,D.target.checkCode_mem D.w T.groundTop h,val_check D.topG _⟩

/-- The seed system whose names are in N[G]. -/
def seed : SeedSystem κ (extension M D.w D.G) L Q :=
  D.seedSystem (internalNames (extension N D.w D.G) v)
    (hereditaryNames_of_transitive _ _ T.model.transitive) (fun l => (T.generic l).atomic)
    (T.model.checkCode_mem v (T.poset.conditions ⊤) T.kappa)
    (D.tailName_code_mem v T.groundTop T.injective T.graph_mem)

private theorem tail_rep (z : ZFSet.{u}) (hz : z ∈ extension M D.w D.G) :
    ∃ η : internalNames (extension N D.w D.G) v,
      ∀ l, η.1.val (D.tail.filter l) = (D.critical l).map z := by
  obtain ⟨τ,hτ,he⟩ := hz
  let a : internalNames M D.w := ⟨τ,hτ⟩
  obtain ⟨b,hb⟩ := D.poset.image_is_name_of_collection D.j D.ground D.target.transitive D.imagePoset a
  let η := b.1.sectionName D.π D.G
  have hη : η.code v ∈ extension N D.w D.G := b.1.sectionCode_mem_extension D.π v D.w D.G D.topG
    (b.1.sectionCode_mem D.target D.w T.groundTop v D.r T.injective D.π T.graph_mem b.2)
  refine ⟨⟨η,hη⟩,fun l => ?_⟩
  have h := (D.lifted l).val a b.1 hb
  have he' : (⟨a.1.val D.G,a.1,a.2,rfl⟩ : extension M D.w D.G) = ⟨z,τ,hτ,he⟩ := Subtype.ext he
  exact (Name.val_sectionName D.π D.G (D.tail.filter l) b.1).trans (h.symm.trans
    ((congrArg (fun t => ((D.lifted l).embedding t).1) he').trans (Elementary.map_val _ _).symm))

/-- Lemma 5.3(2). Positivity of the ξ-th entry is determined in N[G] by
whether a tail condition forces κ ∈ j(σ)_G(ξ) for the sequence name σ. -/
theorem null_indices (hs : SameSubsets (vertex κ) (extension M D.w D.G) (extension N D.w D.G))
    (hdef : ∃ ψ, DefinesForcing T.poset (memEval (0 : Fin 3) 1 2) ψ)
    (f : κ.ord.toType → D.algebra)
    (hf : graph (vertex κ) (fun x => subsetCode (vertex κ) (f x).1) ∈ extension M D.w D.G) :
    subsetCode (vertex κ) {x | f x ∈ T.seed.ideal} ∈ extension M D.w D.G := by
  let W' := extension N D.w D.G
  let F := graph (vertex κ) (fun x => subsetCode (vertex κ) (f x).1)
  let φ := memEval (0 : Fin 3) 1 2
  obtain ⟨η,hη⟩ := T.tail_rep F hf
  let k := T.poset.checkInternal T.model (⟨_,T.kappa⟩ : W')
  have hd : ZFSet.range (vertex κ) ∈ W' := (range_eq_subsetCode _).symm ▸ T.kappa
  let d (x : κ.ord.toType) : W' := ⟨_,T.model.transitive hd (ZFSet.mem_range.2 ⟨x,rfl⟩)⟩
  let a (x : κ.ord.toType) := T.poset.names3 T.model k η (d x)
  let S := {x | ∃ p : Q, Forces (internalNames W' v) φ (a x) Fin.elim0 p}
  obtain ⟨ψ,hψ⟩ := hdef
  have hS : subsetCode (vertex κ) S ∈ W' := T.poset.forcedIndices T.model ordinalValue_injective hd φ ψ hψ k η
  have hreal (x : κ.ord.toType) (l : L) :
      φ.Realize (interpret _ (D.tail.filter l) ∘ a x) ↔ kappaSet κ ∈ (D.critical l).map (subsetCode (vertex κ) (f x).1) := by
    have ht : ⊤ ∈ D.tail.filter l := by obtain ⟨p,hp⟩ := D.tail.nonempty l; exact D.tail.up l le_top hp
    rw [show φ = _ from rfl,realize_memEval (interpretations_transitive (T.generic l).hereditary _)]
    change (check (kappaSet κ)).val (D.tail.filter l) ∈ valueAt (η.1.val _) ((check (vertex κ x)).val _) ↔ _
    rw [val_check ht,val_check ht,hη,← (D.critical l).fixed x,← (D.critical l).eval hf]
    · rw [show valueAt F (vertex κ x) = _ from valueAt_graph ordinalValue_injective x]
    · exact D.sourceOps.transitive T.seed.carrier_mem (mem_subsetCode.2 ⟨x,trivial,rfl⟩)
  have hi : {x | f x ∈ T.seed.ideal} = Set.univ \ S := by
    ext x
    change T.seed.seedValue (f x) = ⊥ ↔ True ∧ ¬ ∃ p : Q, Forces (internalNames W' v) φ (a x) Fin.elim0 p
    rw [T.seed.value_eq_bot,true_and]
    constructor
    · rintro hn ⟨p,hp⟩
      obtain ⟨l,hl⟩ := D.tail.covering p
      exact hn l ((hreal x l).1 (((T.generic l).truth φ (a x)).2 ⟨p,hl,hp⟩))
    · intro hn l h
      obtain ⟨p,_,hp⟩ := ((T.generic l).truth φ (a x)).1 ((hreal x l).2 h)
      exact hn ⟨p,hp⟩
  rw [hi,subsetCode_diff ordinalValue_injective]
  exact D.sourceOps.diff_mem T.seed.carrier_mem ((hs S).2 hS)

end Tail
end
end Forcing.ProductLift
