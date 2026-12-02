import StationaryPH.Iteration.PairedGeneric
import StationaryPH.Collapse.Comparison

namespace Forcing.DenseIso
open Set FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {P Q C : Type u} [Preorder P] [Preorder Q] [Preorder C] {V N : Set ZFSet.{u}}
variable {w : P → ZFSet.{u}} {v : Q → ZFSet.{u}} {c : C → ZFSet.{u}}

omit [Preorder P] [Preorder Q] in
theorem fst_mem (N₀ : ZFCMinus N) (G : Set P) {H : Set Q} (hn : H.Nonempty)
    (h : subsetCode (prodCode w v) (G ×ˢ H) ∈ N) : subsetCode w G ∈ N := by
  let f (i : G ×ˢ H) := prodCode w v i.1
  have src : ZFSet.range f ∈ N := h
  have im := N₀.separationReplacement.image_mem src (.first .input)
  have eq : ZFSet.range (fun i : G ×ˢ H => firstCoord (f i)) = subsetCode w G := by
    ext z; rw [ZFSet.mem_range,mem_subsetCode]
    constructor
    · rintro ⟨i,h⟩; exact ⟨_,i.2.1,(firstCoord_pair _ _).symm.trans h⟩
    · obtain ⟨q,hq⟩ := hn
      rintro ⟨p,hp,rfl⟩
      exact ⟨⟨(p,q),hp,hq⟩,firstCoord_pair _ _⟩
  exact eq ▸ im

/-- The inverse dense isomorphism reconstructs the first factor of a product inside N[K]. -/
theorem first_factor (V₀ : ZFCMinus V) (N₀ : ZFCMinus N)
    (pV : PosetIn V (prodCode w v)) (pN : PosetIn N (prodCode w v))
    (hw : Function.Injective w) (hv : Function.Injective v) (hc : Function.Injective c)
    {E : Set (P × Q)} {F : Set C} (e : E ≃o F) (eV : code (prodCode w v) c e ∈ V) (eN : code (prodCode w v) c e ∈ N)
    (dE : ∀ t, ∃ q ∈ E, q ≤ t) (G : Set P) (H : Set Q) (hn : H.Nonempty)
    (gen : GenericOver V (prodCode w v) (G ×ˢ H)) (hC : subsetCode c (image e (G ×ˢ H)) ∈ N) :
    subsetCode w G ∈ N := by
  have hu := image_mem N₀ pN hc (prodCode_injective hw hv) e.symm (code_symm_mem N₀ e eN) _ hC
  rw [image_symm V₀ pV (prodCode_injective hw hv) e eV dE gen] at hu
  exact fst_mem N₀ G hn hu

end
end Forcing.DenseIso

namespace Threading.Material
open Set FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
open scoped InitialSeg
universe u
variable {K A Q C J : Type u} [LinearOrder K] [WellFoundedLT K] [AddCommGroup A] [Preorder Q] [Preorder C]
  [LinearOrder J] [WellFoundedLT J] {V N : Set ZFSet.{u}}

/-- Under (7.1), the generic on the κ-coordinate recovers r and the last rows in N[K]. -/
theorem recover_filters (c : A ↪ ZFSet.{u}) (q : Q ↪ ZFSet.{u}) (v : C ↪ ZFSet.{u})
    (V₀ : ZFCMinus V) (N₀ : ZFCMinus N)
    (pV : PosetIn V (prodCode (pairedCode (K := K) c) q)) (pN : PosetIn N (prodCode (pairedCode (K := K) c) q))
    {E : Set (Paired K A × Q)} {F : Set C} (e : E ≃o F)
    (eV : DenseIso.code (prodCode (pairedCode c) q) v e ∈ V) (eN : DenseIso.code (prodCode (pairedCode c) q) v e ∈ N)
    (dE : ∀ t, ∃ s ∈ E, s ≤ t) (f : K <i J) {G : Set (Approx K A)}
    (high : ∀ a, ∃ p ∈ G, a ≤ p.height) (gd : DirectedOn (· ≥ ·) G) (gu : IsUpperSet G)
    {T : Set (Thread (genericTwo G high))} (tu : IsUpperSet T) (th : ∀ a, ∃ t ∈ T, a ≤ t.height)
    (H : Set Q) (hn : H.Nonempty)
    (gen : GenericOver V (prodCode (pairedCode c) q) (pairedFilter high gd gu T ×ˢ H))
    (hC : subsetCode v (DenseIso.image e (pairedFilter high gd gu T ×ˢ H)) ∈ N) :
    subsetCode (Approx.code (entryCoding c)) G ∈ N ∧ subsetCode (lastCode f.orderIsoIio (entryCoding c)) T ∈ N := by
  have hD := DenseIso.first_factor V₀ N₀ pV pN (pairedCode_injective c) q.injective v.injective e eV eN dE _ H hn gen hC
  obtain ⟨hr,ht⟩ := reconstruct c high gd gu N₀ tu th hD
  exact ⟨hr,funext (lastCode_eq_rows c high f) ▸ ht⟩

end Threading.Material
