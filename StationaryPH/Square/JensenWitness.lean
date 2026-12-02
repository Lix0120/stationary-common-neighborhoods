import StationaryPH.Square.JensenLimit

namespace Square.ElementaryLimit
open FirstOrder FirstOrder.Language Forcing Extraction.InternalSets Set
open Constructible (ordinal)
universe u
variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
variable {M : I → Type u} [∀ i, setLanguage.Structure (M i)]
variable (f : ∀ i j, i ≤ j → M i ↪ₑ[setLanguage] M j)
local notation "F" => embeddings f
variable [DirectedSystem M (fun i j h => embeddings f i j h)]
local notation "incl" => DirectLimit.of setLanguage I M F
noncomputable section

/-- Shelah–Stanley, Proposition 6.1, (4). An elementary system on a cofinal chain
of Q, with a witness at one stage, gives a constructible witness at its supremum.
The three parameters of φ are J_α, B ∩ α, and d. -/
theorem witness_in_L {β θ : I → Ordinal.{u}}
    (e : ∀ i, M i ≃[setLanguage] (Jensen.level (β i)).toSet)
    (upper : ∀ s : ℕ → I, ∃ i, ∀ n, s n ≤ i)
    (o : Ordinals f θ) (B : Set (Ordinal.{u})) (bounded : ∀ γ ∈ B, γ < ⨆ i, θ i)
    (b : ∀ i, M i) (hb : ∀ i x, mem x (b i) ↔ ∃ γ, γ.1 ∈ B ∧ o.val i γ = x)
    (coh : ∀ i j (h : i ≤ j), f i j h (b i) = b j)
    (φ : Jensen.Delta (Fin 3)) (i : I) (small : θ i < β i)
    (top : (e i (o.top i)).1 = ordinal (θ i)) (d : M i)
    (hd : (e i d).1 ⊆ ordinal (θ i))
    (bad : ¬ φ.eval ![Jensen.level (θ i),(e i (b i)).1,(e i d).1]) :
    ∃ D ∈ Constructible.universeL, D ⊆ ordinal (⨆ k, θ k) ∧
      ¬ φ.eval ![Jensen.level (⨆ k, θ k),(ordinal (⨆ k, θ k)).sep (fun z => z.rank ∈ B),D] := by
  obtain ⟨δ,j,equal,_,_⟩ := embeddings_into_level f e upper
  let g := (j i).comp (e i).symm.toElementaryEmbedding
  have val (x : M i) : (g (e i x)).1 = collapse mem (limitWF f e upper) (incl i x) := by
    change (j i ((e i).symm (e i x))).1 = _
    rw [Language.Equiv.symm_apply_apply]; exact equal i x
  have top' := (val (o.top i)).trans (collapse_top f o (limitWF f e upper) i)
  have b' := (val (b i)).trans (collapse_inter f o (limitWF f e upper) B bounded b hb coh i)
  let level : (Jensen.level (β i)).toSet := ⟨Jensen.level (θ i),Jensen.level_mem_level small⟩
  have hJ : (g level).1 = Jensen.level (⨆ k, θ k) := Jensen.map_level g small _ top top'
  have hsub := (Jensen.map_subset (Jensen.transitive_level _) (Jensen.transitive_level _) g (e i d) (e i (o.top i))).2 (top.symm ▸ hd)
  let a : Fin 3 → (Jensen.level (β i)).toSet := ![level,e i (b i),e i d]
  have H := Jensen.map_delta (Jensen.transitive_level _) (Jensen.transitive_level _) g φ a
  have before : (fun k => (a k).1) = ![Jensen.level (θ i),(e i (b i)).1,(e i d).1] := by funext k; fin_cases k <;> rfl
  have after : (fun k => (g (a k)).1) = ![Jensen.level (⨆ k, θ k),
      (ordinal (⨆ k, θ k)).sep (fun z => z.rank ∈ B),(g (e i d)).1] := by
    funext k; fin_cases k
    · exact hJ
    · exact b'
    · rfl
  rw [before,after] at H
  exact ⟨(g (e i d)).1,Constructible.universeL_transitive (Jensen.level_mem_universeL δ) (g (e i d)).2,
    top' ▸ hsub,fun h => bad (H.1 h)⟩

end
end Square.ElementaryLimit
