import StationaryPH.Forcing.SetFormulas
import StationaryPH.Forcing.SetOperations

namespace Forcing
open Set FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section

namespace Elementary
variable {W N : Set ZFSet.{u}} (j : W ↪ₑ[setLanguage] N)

def map (z : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : z ∈ W then (j ⟨z,h⟩).val else ∅

theorem map_val {z : ZFSet.{u}} (hz : z ∈ W) : map j z = (j ⟨z,hz⟩).val := by
  simp [map,hz]

private theorem preserves_set {I : Type} (hW : SetFormula.Transitive W) (hN : SetFormula.Transitive N)
    (F : (I → ZFSet.{u}) → ZFSet.{u}) (ϕ : {A : Type} → A → (I → A) → Fml A)
    (hϕ : ∀ (V : Set ZFSet.{u}) (_ : SetFormula.Transitive V) {A : Type} (ρ : A → V) (z : A) (a : I → A),
      (ϕ z a).Realize ρ ↔ (ρ z).1 ∈ F (fun i => (ρ (a i)).1))
    (a : I → W) (hf : F (fun i => (a i).1) ∈ W) (hf' : F (fun i => (j (a i)).1) ∈ N) :
    map j (F (fun i => (a i).1)) = F (fun i => (j (a i)).1) := by
  let ρ : I ⊕ Unit → W := Sum.elim a fun _ => ⟨F (fun i => (a i).1),hf⟩
  let ψ : Fml (I ⊕ Unit) := allSets fun l z =>
    (isMem z (l (Sum.inr ()))).iff (ϕ z (fun i => l (Sum.inl i)))
  have h : ψ.Realize ρ := by
    apply (realize_allSets _ _).2
    intro z
    rw [Language.Formula.realize_iff,realize_isMem,hϕ W hW]; rfl
  rw [map_val j hf]
  apply ext_on (fun _ hz => hN (j ⟨_,hf⟩).2 hz) (fun _ hz => hN hf' hz)
  intro z
  have H := (realize_allSets _ _).1 ((j.map_formula ψ ρ).2 h) z
  rw [Language.Formula.realize_iff,realize_isMem,hϕ N hN] at H
  exact H

private theorem preserves₂ (hW : SeparationReplacement W) (hN : SeparationReplacement N)
    (F : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (ϕ : {A : Type} → A → A → A → Fml A)
    (hϕ : ∀ (V : Set ZFSet.{u}) (_ : SetFormula.Transitive V) {A : Type} (ρ : A → V) (z a b : A),
      (ϕ z a b).Realize ρ ↔ (ρ z).1 ∈ F (ρ a).1 (ρ b).1)
    (hF : ∀ {V : Set ZFSet.{u}}, SeparationReplacement V → ∀ {a b}, a ∈ V → b ∈ V → F a b ∈ V)
    {a b : ZFSet.{u}} (ha : a ∈ W) (hb : b ∈ W) : map j (F a b) = F (map j a) (map j b) := by
  let f : Bool → W := fun t => if t then ⟨b,hb⟩ else ⟨a,ha⟩
  rw [map_val j ha,map_val j hb]
  exact preserves_set j hW.transitive hN.transitive (fun g => F (g false) (g true))
    (fun z t => ϕ z (t false) (t true))
    (fun V hV _ ρ z t => hϕ V hV ρ z (t false) (t true)) f (hF hW ha hb)
    (hF hN (j ⟨a,ha⟩).2 (j ⟨b,hb⟩).2)

theorem map_valueAt (hW : SeparationReplacement W) (hN : SeparationReplacement N)
    {a b : ZFSet.{u}} (ha : a ∈ W) (hb : b ∈ W) :
    map j (valueAt a b) = valueAt (map j a) (map j b) :=
  preserves₂ j hW hN valueAt memEval (fun _ hV => realize_memEval hV) valueAt_mem_model ha hb

private theorem preserves_preimage (hW : SeparationReplacement W) (hN : SeparationReplacement N)
    {d r a : ZFSet.{u}} (hd : d ∈ W) (hr : r ∈ W) (ha : a ∈ W) :
    map j (preimageAlong d r a) = preimageAlong (map j d) (map j r) (map j a) := by
  let f : Fin 3 → W := ![⟨d,hd⟩,⟨r,hr⟩,⟨a,ha⟩]
  rw [map_val j hd,map_val j hr,map_val j ha]
  exact preserves_set j hW.transitive hN.transitive (fun t => preimageAlong (t 0) (t 1) (t 2))
    (fun z t => memPreimage z (t 0) (t 1) (t 2))
    (fun _ hV _ ρ z t => realize_memPreimage hV ρ z (t 0) (t 1) (t 2)) f
    (preimageAlong_mem_model hW hd hr ha) (preimageAlong_mem_model hN (j ⟨d,hd⟩).2 (j ⟨r,hr⟩).2 (j ⟨a,ha⟩).2)

private theorem preserves_prop₂ (P : ZFSet.{u} → ZFSet.{u} → Prop) (ϕ : {A : Type} → A → A → Fml A)
    (hW : SetFormula.Transitive W) (hN : SetFormula.Transitive N)
    (hϕ : ∀ (V : Set ZFSet.{u}) (_ : SetFormula.Transitive V) {A : Type} (ρ : A → V) (a b : A),
      (ϕ a b).Realize ρ ↔ P (ρ a).1 (ρ b).1)
    {a b : ZFSet.{u}} (ha : a ∈ W) (hb : b ∈ W) (h : P a b) : P (map j a) (map j b) := by
  let ρ : Bool → W := fun t => if t then ⟨b,hb⟩ else ⟨a,ha⟩
  rw [map_val j ha,map_val j hb]
  exact (hϕ N hN (j ∘ ρ) false true).1 ((j.map_formula _ ρ).2 ((hϕ W hW ρ false true).2 h))

/-- An elementary embedding between transitive models gives the operations
of a lift once its critical point and its value at κ are given. -/
def criticalLift {K : Type u} {v : K → ZFSet.{u}} (hW : SeparationReplacement W) (hN : SeparationReplacement N)
    (hK : subsetCode v univ ∈ W) (hfix : ∀ a, map j (v a) = v a)
    (hmove : subsetCode v univ ∈ map j (subsetCode v univ)) : CriticalLift W v := by
  refine ⟨map j,hfix,hmove,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact preserves_prop₂ j (· ∈ ·) isMem hW.transitive hN.transitive (fun _ _ => realize_isMem)
  · exact preserves_prop₂ j (· ⊆ ·) isSubset hW.transitive hN.transitive (fun _ hV => realize_isSubset hV)
  · have he : (∅ : ZFSet.{u}) = subsetCode v univ \ subsetCode v univ := by
      apply ZFSet.ext; simp [ZFSet.mem_diff]
    have h := preserves₂ j hW hN (· \ ·) (fun z a b => isMem z a ⊓ (isMem z b).not)
      (fun _ _ _ _ _ _ => by simp [ZFSet.mem_diff]) (fun hV => hV.diff_mem) hK hK
    dsimp only at h
    rw [← he] at h
    rw [h]; apply ZFSet.ext; simp [ZFSet.mem_diff]
  · exact preserves₂ j hW hN (· ∪ ·) (fun z a b => isMem z a ⊔ isMem z b)
      (fun _ _ _ _ _ _ => by simp [ZFSet.mem_union]) union_mem_model
  · exact preserves₂ j hW hN (· ∩ ·) (fun z a b => isMem z a ⊓ isMem z b)
      (fun _ _ _ _ _ _ => by simp [ZFSet.mem_inter]) inter_mem_model
  · exact preserves₂ j hW hN (· \ ·) (fun z a b => isMem z a ⊓ (isMem z b).not)
      (fun _ _ _ _ _ _ => by simp [ZFSet.mem_diff]) (fun hV => hV.diff_mem)
  · exact map_valueAt j hW hN
  · exact preserves₂ j hW hN unionAlong memUnionAlong (fun _ hV => realize_memUnionAlong hV) unionAlong_mem_model
  · exact preserves₂ j hW hN diagonalAlong memDiagonal (fun _ hV => realize_memDiagonal hV) diagonalAlong_mem_model
  · exact preserves_preimage j hW hN
  · exact preserves_prop₂ j OrdinalClosed isClosed hW.transitive hN.transitive (fun _ hV => realize_isClosed hV)

end Elementary
end
end Forcing
