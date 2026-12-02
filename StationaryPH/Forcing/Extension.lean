import StationaryPH.Forcing.Restriction
import StationaryPH.Hereditary

namespace Forcing

open Set Extraction.InternalSets
universe u
variable {K P : Type u}

/-- The ordinary set of ordered pairs that codes a recursive forcing name. -/
noncomputable def Name.code (w : P → ZFSet.{u}) : Name P → ZFSet.{u}
  | .mk _ child cond => ZFSet.range (fun i => ZFSet.pair ((child i).code w) (w (cond i)))

/-- Interpretations of names whose set codes are in the ground class. -/
def extension (W : Set ZFSet.{u}) (w : P → ZFSet.{u}) (G : Set P) : Set ZFSet.{u} :=
  {x | ∃ τ : Name P, τ.code w ∈ W ∧ τ.val G = x}

/-- Evaluation of the tags under the generic filter. -/
def SubsetName.evalSet (a : SubsetName P K) (G : Set P) : Set K :=
  {x | ∃ p ∈ G, (x,p) ∈ a}

theorem SubsetName.val_eq [Top P] (a : SubsetName P K) {G : Set P} (ht : ⊤ ∈ G)
    (v : K → ZFSet.{u}) : (a.toName v).val G = subsetCode v (a.evalSet G) := by
  apply ZFSet.ext
  intro z
  change z ∈ ZFSet.range _ ↔ _
  rw [ZFSet.mem_range,mem_subsetCode]
  constructor
  · rintro ⟨⟨⟨⟨x,p⟩,hp⟩,hG⟩,he⟩
    change (check (v x)).val G = z at he
    exact ⟨x,⟨p,hG,hp⟩,(val_check ht _).symm.trans he⟩
  · rintro ⟨x,⟨p,hp,h⟩,rfl⟩
    exact ⟨⟨⟨(x,p),h⟩,hp⟩,val_check ht _⟩

/-- Evaluation of the canonical name (3.1) from atomic truth for the input name. -/
theorem val_niceRestriction [Preorder P] [OrderTop P] (τ : Name P) (v : K → ZFSet.{u})
    (G : Set P) (ht : ⊤ ∈ G)
    (hat : ∀ x, v x ∈ τ.val G ↔ ∃ p ∈ G, Name.ForcesMem (check (v x)) τ p) :
    ((niceRestriction τ v).toName v).val G = τ.val G ∩ ZFSet.range v := by
  rw [SubsetName.val_eq _ ht]
  apply ZFSet.ext
  intro z
  rw [mem_subsetCode,ZFSet.mem_inter,ZFSet.mem_range]
  exact ⟨fun ⟨x,h,he⟩ => ⟨he ▸ (hat x).2 h,x,he⟩,
    fun ⟨h,x,he⟩ => ⟨x,(hat x).1 (he.symm ▸ h),he⟩⟩

/-- Every subset of the domain in the extension can be represented by its canonical
name (3.1), if the latter is in the internal H(κ⁺) and atomic truth holds. -/
theorem small_name_in_extension [Preorder P] [OrderTop P] {W : Set ZFSet.{u}} {w : P → ZFSet.{u}}
    {v : K → ZFSet.{u}} {G : Set P} (ht : ⊤ ∈ G)
    (hsmall : ∀ τ : Name P, τ.code w ∈ W →
      Hereditary W v (((niceRestriction τ v).toName v).code w))
    (hat : ∀ τ : Name P, τ.code w ∈ W → ∀ x, v x ∈ τ.val G ↔ ∃ p ∈ G, Name.ForcesMem (check (v x)) τ p)
    {S : Set K} (hS : subsetCode v S ∈ extension W w G) :
    ∃ σ : Name P, Hereditary W v (σ.code w) ∧ σ.val G = subsetCode v S := by
  obtain ⟨τ,hτ,he⟩ := hS
  refine ⟨_,hsmall τ hτ,?_⟩
  rw [val_niceRestriction τ v G ht (hat τ hτ), he]
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_inter]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  obtain ⟨a,_,ha⟩ := mem_subsetCode.1 h
  exact ZFSet.mem_range.2 ⟨a,ha⟩

/-- The transfer in Lemma 5.2 from the internal availability of the names (3.1)
of hereditary size at most κ and the atomic forcing theorem in the two models. -/
theorem same_subsets_extension [Preorder P] [OrderTop P]
    {M N : Set ZFSet.{u}} {v : K → ZFSet.{u}} (hM : SeparationReplacement M)
    (hN : SeparationReplacement N) (hcM : CollapseClosed M v) (hcN : CollapseClosed N v)
    (hv : Function.Injective v) (e : K × K ≃ K) (heM : graph (prodCode v v) (v ∘ e) ∈ M)
    (heN : graph (prodCode v v) (v ∘ e) ∈ N) (hs : SameSubsets v M N)
    (w : P → ZFSet.{u}) (G : Set P) (ht : ⊤ ∈ G)
    (hsmall : ∀ W ∈ ({M,N} : Set (Set ZFSet.{u})), ∀ τ : Name P, τ.code w ∈ W →
      Hereditary W v (((niceRestriction τ v).toName v).code w))
    (hat : ∀ W ∈ ({M,N} : Set (Set ZFSet.{u})), ∀ τ : Name P, τ.code w ∈ W →
      ∀ x, v x ∈ τ.val G ↔ ∃ p ∈ G, Name.ForcesMem (check (v x)) τ p) :
    SameSubsets v (extension M w G) (extension N w G) := by
  have hh := same_hereditary hM hN hcM hcN hv e heM heN hs
  have hmem {W : Set ZFSet.{u}} (hW : SetOperations W) {x : ZFSet.{u}} (hx : Hereditary W v x) : x ∈ W := by
    obtain ⟨_,h,_,hx,_⟩ := (hereditary_iff hW).1 hx
    exact hW.transitive h hx
  intro S
  constructor
  · intro hS
    obtain ⟨σ,hσ,he⟩ := small_name_in_extension ht (hsmall M (by simp)) (hat M (by simp)) hS
    exact ⟨σ,hmem hN.toSetOperations ((hh _).1 hσ),he⟩
  · intro hS
    obtain ⟨σ,hσ,he⟩ := small_name_in_extension ht (hsmall N (by simp)) (hat N (by simp)) hS
    exact ⟨σ,hmem hM.toSetOperations ((hh _).2 hσ),he⟩

end Forcing
