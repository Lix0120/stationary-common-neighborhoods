import StationaryPH.Iteration.ThreadGeneric
import StationaryPH.Iteration.DenseIsomorphism

namespace Threading.Material
open Set FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {K A : Type u} [LinearOrder K] [WellFoundedLT K] [OrderBot K] [NoMaxOrder K] [AddCommGroup A] (c : A ↪ ZFSet.{u})
private abbrev w := Approx.code (entryCoding (K := K) c)
variable {M : Set ZFSet.{u}} {r : Set (Approx K A)}
variable (high : ∀ a, ∃ p ∈ r, a ≤ p.height)

set_option maxHeartbeats 800000 in
/-- The generic extensions by R followed by T(Φ) and by D are equal. -/
theorem paired_extension (W : ZFCMinus M) (hK : ZFSet.range (ordinalValue (K := K)) ∈ M) (rc : ZFSet.range (w (K := K) c) ∈ M)
    (D : PosetIn M (pairedCode (K := K) c)) (g : GenericOver M (w c) r) {T : Set (Thread (genericTwo r high))}
    (t : GenericOver (extension M (w c) r) (threadCode c high g.dir g.up) T) :
    extension (extension M (w c) r) (threadCode c high g.dir g.up) T = extension M (pairedCode c) (pairedFilter high g.dir g.up T) := by
  let R := Approx.posetIn (entryCoding c) W rc
  let U := R.extension_zfc W (Approx.code_injective _) g
  have sub := ground_subset_extension W (R.conditions ⊤) (g.top_mem R)
  let pos := thread_poset c high g.dir g.up U (D.of_subset sub) (g.code_mem_extension W R)
  let TT := pos.extension_zfc U (threadCode_injective c high g.dir g.up) t
  have rT := ground_subset_extension U (pos.conditions ⊤) (t.top_mem pos)
  have hT := t.code_mem_extension U pos
  let h := paired_generic c high g.dir g.up W rc D g t
  let DD := D.extension_zfc W (pairedCode_injective c) h
  have hD := h.code_mem_extension W D
  have subD := ground_subset_extension W (D.conditions ⊤) (h.top_mem D)
  have rD := (reconstruct c high g.dir g.up DD t.up (thread_heights c high g.dir g.up U (sub hK) pos t) hD).1
  have eq := pairedFilter_code c high g.dir g.up T
  exact Subset.antisymm (extension_subset_of_generic_mem DD (extension_subset_of_generic_mem DD subD (Approx.code_injective _) rD)
    (threadCode_injective c high g.dir g.up) (eq ▸ hD))
    (extension_subset_of_generic_mem TT (sub.trans rT) (pairedCode_injective c) (eq.symm ▸ hT))

variable {C Q : Type u} [Preorder C] [OrderTop C] [Preorder Q] {wc : C → ZFSet.{u}} {wq : Q → ZFSet.{u}}

set_option maxHeartbeats 900000 in
/-- In Lemma 7.4, the three successive generics for T(Φ), C and Q′ give
a D × C-generic and a Q′-generic over the image of the first filter under (7.1). -/
theorem auxiliary_generics (W : ZFCMinus M) (hK : ZFSet.range (ordinalValue (K := K)) ∈ M) (rc : ZFSet.range (w (K := K) c) ∈ M)
    (D : PosetIn M (pairedCode (K := K) c)) (cp : PosetIn M wc) (hc : Function.Injective wc)
    (g : GenericOver M (w c) r) {T : Set (Thread (genericTwo r high))}
    (t : GenericOver (extension M (w c) r) (threadCode c high g.dir g.up) T)
    {H : Set C} (h : GenericOver (extension (extension M (w c) r) (threadCode c high g.dir g.up) T) wc H)
    {H' : Set Q} (h' : GenericOver (extension (extension (extension M (w c) r) (threadCode c high g.dir g.up) T) wc H) wq H')
    {S : Set (Paired K A × C)} {B : Set C} (e : S ≃o B) (em : DenseIso.code (prodCode (pairedCode c) wc) wc e ∈ M) :
    let G := pairedFilter high g.dir g.up T ×ˢ H
    GenericOver M (prodCode (pairedCode c) wc) G ∧ GenericOver (extension M wc (DenseIso.image e G)) wq H' := by
  let F := pairedFilter high g.dir g.up T
  let gF := paired_generic c high g.dir g.up W rc D g t
  have eq := paired_extension c high W hK rc D g t
  rw [eq] at h h'
  have FK := D.extension_zfc W (pairedCode_injective c) gF
  have sub := ground_subset_extension W (D.conditions ⊤) (gF.top_mem D)
  have cp' := cp.of_subset sub
  have U := cp'.extension_zfc FK hc h
  have j := ground_subset_extension FK (cp'.conditions ⊤) (h.top_mem cp')
  have jm := sub.trans j
  have fg : GenericOver M (prodCode (pairedCode c) wc) (F ×ˢ H) := gF.prod_filter W D cp (pairedCode_injective c) hc h
  have pairMem : subsetCode (prodCode (pairedCode c) wc) (F ×ˢ H) ∈ extension (extension M (pairedCode c) F) wc H := by
    rw [subsetCode_prod]; exact U.prod_mem (j (gF.code_mem_extension W D)) (h.code_mem_extension FK cp')
  have im := DenseIso.image_mem U (cp.of_subset jm) (prodCode_injective (pairedCode_injective c) hc) hc e (jm em) _ pairMem
  exact ⟨fg,h'.of_subset (extension_subset_of_generic_mem U jm hc im)⟩

end
end Threading.Material
