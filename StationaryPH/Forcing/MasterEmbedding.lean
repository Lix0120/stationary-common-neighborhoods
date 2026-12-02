import StationaryPH.Forcing.NamedExtension
import StationaryPH.Forcing.IndexNames

namespace Forcing.ForcedEmbedding
open Set Cardinal FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {P Q : Type u} [Preorder P] [Preorder Q] [OrderTop P] [OrderTop Q]
variable {M N : Set ZFSet.{u}} [Small.{u} N] {w : P → ZFSet.{u}} {v : Q → ZFSet.{u}}
variable {κ : Cardinal.{u}} {G : Set P}

/-- A master condition forces the lift of j on M[G] into the named extension of N. -/
def ofMaster (m : ZFCMinus M) (n : ZFCMinus N) (A : PosetIn M w) (B : PosetIn N v)
    (hw : Function.Injective w) (hv : Function.Injective v) (j : M ↪ₑ[setLanguage] N)
    (hc : (j ⟨_,A.carrier⟩).1 = ZFSet.range v) (ho : (j ⟨_,A.order⟩).1 = orderCode v)
    (f : P → Q) (hf : ∀ s, (j ⟨_,A.conditions s⟩).1 = v (f s)) (ht : f ⊤ = ⊤)
    (gen : GenericOver M w G) (p : Q) (master : ∀ s ∈ G, p ≤ f s)
    (hk : kappaSet κ ∈ M) (fix : ∀ i (hi : vertex κ i ∈ M), (j ⟨_,hi⟩).1 = vertex κ i)
    (move : kappaSet κ ∈ (j ⟨_,hk⟩).1) : ForcedEmbedding (extension M w G) κ Q p := by
  let W := extension M w G
  let D := extensionName N v
  let im (τ : internalNames M w) := (A.image_is_name_of_collection j m n.transitive hc τ).choose
  have code (τ : internalNames M w) : (im τ).1.code v = (j ⟨_,τ.2⟩).1 :=
    (A.image_is_name_of_collection j m n.transitive hc τ).choose_spec
  have lift {k : ℕ} (φ : Fml (Fin k)) (x : Fin k → W) (a : Fin k → internalNames M w)
      (val : ∀ t, (a t).1.val G = (x t).1) (real : φ.Realize x) :
      Holds (internalNames N v) φ (im ∘ a) p := by
    obtain ⟨s,hs,force⟩ := (A.truth_extension m hw gen φ x a val).1 real
    have H := A.preservesForcing B j f im hf (fun τ => (code τ).symm) hc ho
      (fun ψ => ⟨_,A.definesForcing hw m ψ,B.definesForcing hv n ψ⟩) φ a s force
    exact forces_mono _ φ _ _ (master s hs) H
  have ground := ground_subset_extension m (A.conditions ⊤) (gen.top_mem A)
  let name (z : W) := im (nameOfValue z)
  let image (z : W) : modelNames D p := ⟨(name z).1,forcesMem_extensionName hv (name z) p⟩
  have checked (z : M) : (name ⟨z.1,ground z.2⟩).1.ForcesEq (check (j z).1) p := by
    let x : W := ⟨z.1,ground z.2⟩
    let b := A.checkInternal m z
    let a : Fin 2 → internalNames M w := ![nameOfValue x,b]
    let env : Fin 2 → W := ![x,x]
    have val : ∀ t, (a t).1.val G = (env t).1 := by
      intro t; fin_cases t
      · exact val_nameOfValue x
      · exact val_check (gen.top_mem A) z.1
    have he : (name x).1.ForcesEq (im b).1 p := lift (isEq (0 : Fin 2) 1) env a val
      ((realize_isEq _ _ _).2 rfl)
    have hjt : (j ⟨w ⊤,A.conditions ⊤⟩).1 = v ⊤ := (hf ⊤).trans (congrArg v ht)
    have hb := (code b).trans (map_check m n.transitive j w v (A.conditions ⊤) hjt z)
    exact Name.forcesEq_trans he (Name.forcesEq_of_code_eq hv _ _ hb p)
  refine { source := A.extension_zfc m hw gen, kappa_mem := ground hk, target := D, image := image,
           transitive := fun a b q _ => extensionName_transitive hv n.transitive a b q,
           elementary := ?_, fixed := ?_, moved := ?_ }
  · intro k φ a H
    exact (forces_extensionName_iff hv φ (name ∘ a) p).1 (lift φ a (nameOfValue ∘ a) (fun t => val_nameOfValue _) H)
  · intro i _
    have hi := m.transitive hk (mem_subsetCode.2 ⟨i,trivial,rfl⟩)
    simpa only [fix i hi] using checked ⟨_,hi⟩
  · exact Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_symm (checked ⟨_,hk⟩))
      ((Name.forcesMem_check_iff _ _ p).2 move)

end
end Forcing.ForcedEmbedding
