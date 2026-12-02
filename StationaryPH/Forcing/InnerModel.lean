import StationaryPH.Forcing.InnerCheck
import StationaryPH.Iteration.NamedSequence

namespace Forcing.ForcedEmbedding
open Set FirstOrder Cardinal SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {Q : Type u} [Preorder Q] [OrderTop Q] {W : Set ZFSet.{u}} {κ : Cardinal.{u}} {p : Q}

open private Forcing.SetFormula.forces_alls from StationaryPH.Forcing.FormulaCalculus

/-- Universal quantification over target parameters, with fixed parameters in the image of j. -/
theorem universal_with (j : ForcedEmbedding W κ Q p) {n k : ℕ} (φ : Fml (Fin n ⊕ Fin k))
    (a : Fin n → W) (h : ∀ b : Fin k → W, φ.Realize (Sum.elim a b)) (b : Fin k → j.T) :
    Holds j.T φ (Sum.elim (j.image ∘ a) b) p := by
  let F := Language.BoundedFormula.relabel (id : Fin n ⊕ Fin k → Fin n ⊕ Fin k) φ
  have hf : F.alls.Realize a := by
    rw [Language.BoundedFormula.realize_alls]
    intro t
    simpa only [F,Language.BoundedFormula.realize_relabel,Fin.castAdd_zero,Fin.cast_refl,Function.comp_id,
      Subsingleton.elim (t ∘ Fin.natAdd k : Fin 0 → W) default] using h t
  have H := (Forcing.SetFormula.forces_alls F _ p).1 (j.elementary F.alls a hf) b
  have Hv := (forces_relabel φ (id : Fin n ⊕ Fin k → Fin n ⊕ Fin k) _ b p).1 H
  simpa only [Function.comp_id,Fin.castAdd_zero,Fin.cast_refl,Subsingleton.elim (b ∘ Fin.natAdd k : Fin 0 → j.T) Fin.elim0] using Hv

def InnerName (j : ForcedEmbedding W κ Q p) (D x : j.T) (s : Q) :=
  Holds j.T (isName (0 : Fin 2) 1) ![x,D] s

private def Reps (j : ForcedEmbedding W κ Q p) (D : j.T) :=
  {i : j.target.index × Q // ∃ y : j.T, y.1.ForcesEq (j.target.child i.1) i.2 ∧ j.InnerName D y i.2}

/-- The model of values of the material D-names in the forced target, evaluated at H. -/
def innerModel (j : ForcedEmbedding W κ Q p) (D : j.T) (H : Name Q) : Name Q :=
  .mk (Reps j D) (fun i => Name.valuation H (j.target.child i.1.1)) (fun i => i.1.2)

theorem inner_mem (j : ForcedEmbedding W κ Q p) (D : j.T) (H : Name Q) (x : j.T) {q : Q}
    (hq : q ≤ p) (hx : j.InnerName D x q) : (Name.valuation H x.1).ForcesMem (j.innerModel D H) q := by
  intro t ht
  obtain ⟨r,hr,i,_,eq⟩ := Name.forcesMem_iff.1 x.2 t (ht.trans hq)
  let k : Reps j D := ⟨(i,r),x,eq,forces_mono _ _ _ _ (hr.trans ht) hx⟩
  exact ⟨r,hr,k,le_rfl,Name.valuation_congr H eq⟩

theorem inner_local (j : ForcedEmbedding W κ Q p) (D : j.T) (H y : Name Q) {q : Q} (hy : y.ForcesMem (j.innerModel D H) q)
    (t : Q) (ht : t ≤ q) : ∃ r ≤ t, ∃ x : j.T, j.InnerName D x r ∧ y.ForcesEq (Name.valuation H x.1) r := by
  obtain ⟨r,hr,k,hk,he⟩ := hy t ht
  obtain ⟨x,hx,valid⟩ := k.2
  exact ⟨r,hr,x,forces_mono _ _ _ _ hk valid,Name.forcesEq_trans he (Name.valuation_congr H (Name.forcesEq_symm (Name.forcesEq_mono hk hx)))⟩

private theorem components_mem (j : ForcedEmbedding W κ Q p) {a b : Name Q} {q : Q} (hq : q ≤ p)
    (h : (a.orderedPair b).ForcesMem j.target q) : a.ForcesMem j.target q ∧ b.ForcesMem j.target q := by
  have m := j.transitive _ _ q hq h (Name.right_mem_pair (a.unorderedPair a) (a.unorderedPair b) q)
  exact ⟨j.transitive _ _ q hq m (Name.left_mem_pair a b q),j.transitive _ _ q hq m (Name.right_mem_pair a b q)⟩

theorem inner_subname {P : Type u} [Preorder P] {w : P → ZFSet.{u}} (j : ForcedEmbedding W κ Q p)
    (m : PosetIn W w) (a b t : j.T) {s : Q} (hs : s ≤ p) (ha : j.InnerName (j.image ⟨_,m.carrier⟩) a s)
    (he : (b.1.orderedPair t.1).ForcesMem a.1 s) : j.InnerName (j.image ⟨_,m.carrier⟩) b s := by
  let D := j.image ⟨_,m.carrier⟩
  let f : Fin 2 → Fin 1 ⊕ Fin 3 := ![.inr 0,.inl 0]
  let g : Fin 3 → Fin 1 ⊕ Fin 3 := ![.inr 0,.inr 1,.inr 2]
  let f' : Fin 2 → Fin 1 ⊕ Fin 3 := ![.inr 1,.inl 0]
  let nm := isName (0 : Fin 2) 1
  let ed := hasEdge (0 : Fin 3) 1 2
  let φ := (nm.relabel f).imp ((ed.relabel g).imp (nm.relabel f'))
  let ρ : Fin 1 → W := ![⟨_,m.carrier⟩]
  let v : Fin 3 → j.T := ![a,b,t]
  let η := Sum.elim (j.image ∘ ρ) v
  have truth (x : Fin 3 → W) : φ.Realize (Sum.elim ρ x) := by
    simp only [φ,Language.Formula.realize_imp,Language.Formula.realize_relabel]
    let ν := Sum.elim ρ x
    intro h k
    obtain ⟨z,hz⟩ := (realize_isName j.source m (ν ∘ f) 0 1 rfl).1 h
    have ek := (realize_hasEdge j.source.transitive (ν ∘ g) 0 1 2).1 k
    change ZFSet.pair (x 1).1 (x 2).1 ∈ (x 0).1 at ek
    change (x 0).1 = z.1.code w at hz
    rw [hz] at ek
    obtain ⟨i,hi,_⟩ := Name.exists_tag_of_pair_mem_code w z.1 ek
    exact (realize_isName j.source m (ν ∘ f') 0 1 rfl).2 ⟨⟨_,show (z.1.child i).code w ∈ W from hi.symm ▸ (x 1).2⟩,hi.symm⟩
  have H := j.universal_with φ ρ truth v
  have en : η ∘ f = ![a,D] := by funext i; fin_cases i <;> rfl
  have ee : η ∘ g = ![a,b,t] := by funext i; fin_cases i <;> rfl
  have en' : η ∘ f' = ![b,D] := by funext i; fin_cases i <;> rfl
  have hn := (holds_relabel nm f η s).2 (en ▸ ha)
  have hEdge := (j.holds_edge (![a,b,t] : Fin 3 → j.T) hs 0 1 2).2 he
  have hE := (holds_relabel ed g η s).2 (ee ▸ hEdge)
  change Holds j.T nm ![b,D] s
  exact en' ▸ (holds_relabel nm f' η s).1 (H s hs hn s le_rfl hE)

theorem inner_transitive {P : Type u} [Preorder P] {w : P → ZFSet.{u}} (j : ForcedEmbedding W κ Q p)
    (m : PosetIn W w) (H a b : Name Q) (q : Q) (hq : q ≤ p) (ha : a.ForcesMem (j.innerModel (j.image ⟨_,m.carrier⟩) H) q)
    (hb : b.ForcesMem a q) : b.ForcesMem (j.innerModel (j.image ⟨_,m.carrier⟩) H) q := by
  let D := j.image ⟨_,m.carrier⟩
  apply Name.forcesMem_of_dense
  intro t ht
  obtain ⟨s,hs,x,valid,he⟩ := j.inner_local D H a ha t ht
  have mem := Name.forcesMem_congr (Name.forcesEq_refl _ _) he (Name.forcesMem_mono (hs.trans ht) hb)
  obtain ⟨r,hr,c,l,hcl,_,ec⟩ := (Name.mem_valuation H x.1 b s).1 mem s le_rfl
  have hrp := hr.trans (hs.trans (ht.trans hq))
  have hco := j.components_mem hrp (j.transitive _ _ r hrp (Name.forcesMem_mono hrp x.2) hcl)
  obtain ⟨C,hc⟩ := extend_local_name j.target p r j.seed c hco.1
  obtain ⟨L,hl⟩ := extend_local_name j.target p r j.seed l hco.2
  have hpair := Name.forcesMem_congr (Name.forcesEq_symm (Name.orderedPair_congr hc hl)) (Name.forcesEq_refl _ _) hcl
  have hC := j.inner_subname m x C L hrp (forces_mono _ _ _ _ hr valid) hpair
  have hmem := j.inner_mem D H C hrp hC
  exact ⟨r,hr.trans hs,Name.forcesMem_congr (Name.forcesEq_trans (Name.valuation_congr H hc) (Name.forcesEq_symm ec)) (Name.forcesEq_refl _ _) hmem⟩

end
end Forcing.ForcedEmbedding
