import StationaryPH.Forcing.InnerRules

namespace Forcing.ForcedEmbedding
open Set FirstOrder Cardinal SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {P Q : Type u} [Preorder P] [Preorder Q] [OrderTop Q] {W : Set ZFSet.{u}} {κ : Cardinal.{u}} {H : Name Q}
variable {w : P → ZFSet.{u}} {ι : Type}

abbrev denseSource (m : PosetIn W w) (a : ι → internalNames W w) : Fin 2 ⊕ ι → W :=
  Sum.elim ![⟨_,m.carrier⟩,⟨_,m.order⟩] (fun i => ⟨(a i).1.code w,(a i).2⟩)

abbrev denseTarget (j : ForcedEmbedding W κ Q ⊤) (m : PosetIn W w) (a : ι → j.T) : Fin 2 ⊕ ι → j.T :=
  Sum.elim ![j.innerCarrier m,j.innerOrder m] a

/-- A decision predicate dense for ground names is met for all locally valid target names. -/
theorem GenericName.meets_of_dense [Finite ι] {j : ForcedEmbedding W κ Q ⊤} {m : PosetIn W w}
    (g : j.GenericName (j.innerCarrier m) H) (ord : ∀ p q, w q ⊆ w p ↔ p ≤ q)
    (φ : Fml (Unit ⊕ (Fin 2 ⊕ ι)))
    (ground : ∀ (a : ι → internalNames W w) (p : P), ∃ t ≤ p,
      φ.Realize (Sum.elim (fun _ => (⟨w t,m.conditions t⟩ : W)) (denseSource m a)))
    (a : ι → j.T) (s : Q) (valid : ∀ i, j.InnerName (j.innerCarrier m) (a i) s)
    (p : Q) (hp : p ≤ s) : ∃ t ≤ p, ∃ y : j.T, y.1.ForcesMem H t ∧
      Holds j.T φ (Sum.elim (fun _ => y) (j.denseTarget m a)) t := by
  let α := TransferVars ι Unit
  let v : Unit ⊕ (Fin 2 ⊕ ι) → α ⊕ Unit :=
    Sum.elim (fun _ => .inr ()) (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr ∘ Sum.inl))
  let d : α := .inl 0
  let c : α := .inr (.inr ())
  let F : Fml α := (isMem c d).imp (exIn d (fun k y => isSubset (k c) y ⊓ φ.relabel v))
  have source (f : ι → internalNames W w) (z : Unit → W) : F.Realize (sourceArgs m f z) := by
    let ρ := sourceArgs m f z
    intro mem
    obtain ⟨u,hu⟩ := ZFSet.mem_range.1 ((realize_isMem ρ c d).1 mem)
    obtain ⟨t,ht,hF⟩ := ground f u
    apply (realize_exIn j.source.transitive ..).2
    refine ⟨w t,ZFSet.mem_range.2 ⟨t,rfl⟩,Language.Formula.realize_inf.2 ⟨?_,?_⟩⟩
    · apply (realize_isSubset j.source.transitive ..).2
      exact hu ▸ (ord t u).2 ht
    · rw [Language.Formula.realize_relabel]
      convert hF using 1
      funext i
      rcases i with _ | k | i
      · rfl
      · fin_cases k <;> rfl
      · rfl
  apply g.meets_definable_dense φ (j.denseTarget m a) s _ p hp
  intro x r hr hx
  let ρ := j.targetArgs m a (fun _ : Unit => x)
  have L := j.transfer_names m F source a (fun _ : Unit => x) s valid r hr hx
  obtain ⟨t,ht,y,hy,h⟩ := (holds_exIn ..).1 L r le_rfl
  obtain ⟨sub,hφ⟩ := (holds_inf ..).1 h
  let η := addArg ρ y
  have eq : η ∘ v = Sum.elim (fun _ => y) (j.denseTarget m a) := by
    funext i
    rcases i with _|k|i
    · rfl
    · fin_cases k <;> rfl
    · rfl
  exact ⟨t,ht,y,hy,(j.holds_subset η le_top (.inl c) (.inr ())).1 sub,eq ▸ (holds_relabel φ v η t).1 hφ⟩

end
end Forcing.ForcedEmbedding
