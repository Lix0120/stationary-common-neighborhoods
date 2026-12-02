import StationaryPH.Forcing.ProductNames
import StationaryPH.NormalUltrapower

namespace Forcing
open Set Cardinal FirstOrder Extraction Extraction.InternalSets SetFormula
universe u v
noncomputable section

/-- The ground and target embeddings and generic filters in the product factorization of Lemma 5.3. -/
structure ProductLift (κ : Cardinal.{u}) (M N : Set ZFSet.{u}) (L : Type v) (P Q R : Type u)
    [Preorder P] [OrderTop P] [Preorder Q] [OrderTop Q] [Preorder R] [OrderTop R] where
  ground : ZFCMinus M
  target : ZFCMinus N
  j : M ↪ₑ[setLanguage] N
  w : P → ZFSet.{u}
  r : R → ZFSet.{u}
  poset : PosetIn M w
  imagePoset : (j ⟨ZFSet.range w,poset.carrier⟩).1 = ZFSet.range r
  imageTop : (j ⟨w ⊤,poset.conditions ⊤⟩).1 = r ⊤
  π : R ≃o P × Q
  G : Set P
  topG : ⊤ ∈ G
  tail : FilterFamily L Q
  topProduct : ∀ l, (π ⊤).1 ∈ G ∧ (π ⊤).2 ∈ tail.filter l
  lifted : ∀ l, GenericLift j w r G {s | (π s).1 ∈ G ∧ (π s).2 ∈ tail.filter l}
  sourceOps : SeparationReplacement (extension M w G)
  targetOps : ∀ l, SeparationReplacement (extension N r {s | (π s).1 ∈ G ∧ (π s).2 ∈ tail.filter l})
  kappa_mem : kappaSet κ ∈ M
  fixed : ∀ (a : κ.ord.toType) (ha : vertex κ a ∈ M), (j ⟨_,ha⟩).1 = vertex κ a
  moved : kappaSet κ ∈ (j ⟨_,kappa_mem⟩).1

namespace ProductLift
variable {κ : Cardinal.{u}} {M N : Set ZFSet.{u}} {L : Type v} {P Q R : Type u}
    [Preorder P] [OrderTop P] [Preorder Q] [OrderTop Q] [Preorder R] [OrderTop R] (D : ProductLift κ M N L P Q R)

private theorem ground_mem {z : ZFSet.{u}} (hz : z ∈ M) : z ∈ extension M D.w D.G :=
  ⟨check z,D.ground.checkCode_mem D.w (D.poset.conditions ⊤) hz,val_check D.topG z⟩

theorem val_ground (l : L) (a : M) :
    Elementary.map (D.lifted l).embedding a.1 = (D.j a).1 := by
  rw [Elementary.map_val _ (D.ground_mem a.2)]
  exact (D.lifted l).ground D.ground D.target (D.poset.conditions ⊤) D.imageTop D.topG (D.topProduct l) a _

theorem generic_mem : subsetCode D.w D.G ∈ extension M D.w D.G :=
  ⟨genericTags.toName D.w,D.ground.genericCode_mem D.w (D.poset.conditions ⊤) D.poset.carrier,val_generic _ _ D.topG⟩

theorem val_generic_filter (l : L) : Elementary.map (D.lifted l).embedding (subsetCode D.w D.G) =
    subsetCode D.r {s | (D.π s).1 ∈ D.G ∧ (D.π s).2 ∈ D.tail.filter l} := by
  rw [Elementary.map_val _ D.generic_mem]
  exact (D.lifted l).generic D.ground D.target (D.poset.conditions ⊤) D.imageTop D.topG (D.topProduct l)
    D.poset.carrier D.imagePoset D.generic_mem

def critical (l : L) : CriticalLift (extension M D.w D.G) (vertex κ) :=
  Elementary.criticalLift (D.lifted l).embedding D.sourceOps (D.targetOps l) (D.ground_mem D.kappa_mem)
    (fun a => by
      have ha : vertex κ a ∈ M := D.ground.transitive D.kappa_mem (mem_subsetCode.2 ⟨a,trivial,rfl⟩)
      exact (D.val_ground l ⟨_,ha⟩).trans (D.fixed a ha))
    (by rw [D.val_ground l ⟨_,D.kappa_mem⟩]; exact D.moved)

abbrev algebra := subsets D.sourceOps (D.ground_mem D.kappa_mem)

private def groundName (a : D.algebra) : internalNames M D.w := ⟨a.2.choose,a.2.choose_spec.1⟩

private theorem val_groundName (a : D.algebra) : (D.groundName a).1.val D.G = subsetCode (vertex κ) a.1 := a.2.choose_spec.2

private def imageName (a : D.algebra) := Classical.choose
  (D.poset.image_is_name_of_collection D.j D.ground D.target.transitive D.imagePoset (D.groundName a))

private theorem code_imageName (a : D.algebra) : (D.imageName a).1.code D.r =
    (D.j ⟨(D.groundName a).1.code D.w,(D.groundName a).2⟩).1 := Classical.choose_spec
  (D.poset.image_is_name_of_collection D.j D.ground D.target.transitive D.imagePoset (D.groundName a))

/-- The actual Q-name j(τ)_G used to define b_A. -/
def tailName (a : D.algebra) : Name Q := (D.imageName a).1.sectionName D.π D.G

theorem val_tailName (l : L) (a : D.algebra) : (D.tailName a).val (D.tail.filter l) =
    (D.critical l).map (subsetCode (vertex κ) a.1) := by
  rw [tailName,Name.val_sectionName]
  have h := (D.lifted l).val (D.groundName a) (D.imageName a).1 (D.code_imageName a)
  let x := subsetCode (vertex κ) a.1
  have he : (⟨(D.groundName a).1.val D.G,(D.groundName a).1,(D.groundName a).2,rfl⟩ : extension M D.w D.G) =
      ⟨x,a.2⟩ := Subtype.ext (D.val_groundName a)
  change _ = Elementary.map (D.lifted l).embedding x
  exact h.symm.trans ((congrArg (fun z => ((D.lifted l).embedding z).1) he).trans (Elementary.map_val _ a.2).symm)

variable (T : Set (Name Q)) (hT : HereditaryNames T) (hG : ∀ l, AtomicGeneric T (D.tail.filter l))
    (hc : check (kappaSet κ) ∈ T) (hn : ∀ a, D.tailName a ∈ T)

def seedSystem : SeedSystem κ (extension M D.w D.G) L Q :=
  ⟨D.sourceOps,D.ground_mem D.kappa_mem,D.tail,D.critical,D.tailName,T,hT,hG,hc,hn,D.val_tailName⟩

/-- The range calculation for the product lift of a normal ground ultrapower. -/
theorem principal {U : NormalMUltrafilter M (vertex κ)} (N₀ : TransitiveUltrapower U)
    (hj : ∀ (a : M), (D.j a).1 = N₀.j D.ground.separationReplacement
      (show ZFSet.range (vertex κ) ∈ M from (range_eq_subsetCode _).symm ▸ D.kappa_mem) a.1 a.2)
    (hw : Function.Injective D.w) (hr : Function.Injective D.r) (hsep : Separative Q) :
    ∀ q : Q, ∃ a, (D.seedSystem T hT hG hc hn).seedValue a = iota q := by
  apply (D.seedSystem T hT hG hc hn).principal_in_range_of_ultrapower D.ground.separationReplacement
    (fun _ ha => D.ground_mem ha) ((range_eq_subsetCode _).symm ▸ D.kappa_mem) N₀
    (fun l a ha => (D.val_ground l ⟨a,ha⟩).trans (hj ⟨a,ha⟩)) D.w hw D.poset.carrier D.r hr
    (D.imagePoset.symm.trans (hj _)) D.π D.G D.topG D.generic_mem hsep D.val_generic_filter

end ProductLift
end
end Forcing
