import StationaryPH.Forcing.LiftedColors

namespace Forcing
open Set Cardinal FirstOrder Extraction Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {κ : Cardinal.{u}} {W : Set ZFSet.{u}} {Q : Type u} [Preorder Q] [OrderTop Q]

/-- The names that p forces to be in the named model. -/
def modelNames (D : Name Q) (p : Q) : Set (Name Q) := {σ | σ.ForcesMem D p}

/-- An elementary embedding of W into a transitive model, forced below p, with critical point κ.
The formulas in the target quantify over the names p forces to be in the model. -/
structure ForcedEmbedding (W : Set ZFSet.{u}) (κ : Cardinal.{u}) (Q : Type u) [Preorder Q] [OrderTop Q] (p : Q) where
  source : ZFCMinus W
  kappa_mem : kappaSet κ ∈ W
  target : Name Q
  transitive : ∀ a b : Name Q, ∀ q ≤ p, a.ForcesMem target q → b.ForcesMem a q → b.ForcesMem target q
  image : W → modelNames target p
  elementary : ∀ {n : ℕ} (φ : Fml (Fin n)) (a : Fin n → W),
    φ.Realize a → Holds (modelNames target p) φ (image ∘ a) p
  fixed : ∀ i (hi : vertex κ i ∈ W), (image ⟨vertex κ i,hi⟩).1.ForcesEq (check (vertex κ i)) p
  moved : (check (kappaSet κ)).ForcesMem (image ⟨_,kappa_mem⟩).1 p

namespace ForcedEmbedding
variable {p : Q} (j : ForcedEmbedding W κ Q p)

abbrev T := modelNames j.target p
abbrev algebra := subsets j.source.separationReplacement j.kappa_mem
abbrev subsetVal (a : j.algebra) : W := ⟨_,a.2⟩
abbrev k : W := ⟨_,j.kappa_mem⟩
abbrev seed : j.T := ⟨check (kappaSet κ),j.transitive _ _ p le_rfl (j.image j.k).2 j.moved⟩
abbrev ord (x : κ.ord.toType) : W := ⟨_,j.source.transitive j.kappa_mem (mem_subsetCode.2 ⟨x,trivial,rfl⟩)⟩
abbrev checked (x : κ.ord.toType) : j.T := ⟨check (vertex κ x),j.transitive _ _ p le_rfl j.seed.2
  ((Name.forcesMem_check_iff (vertex κ x) (kappaSet κ) p).2 (mem_subsetCode.2 ⟨x,trivial,rfl⟩))⟩
abbrev value (a : j.algebra) := memValue j.seed.1 (j.image (j.subsetVal a)).1

theorem row_eval (F : W) (a : j.algebra) (x : κ.ord.toType) (h : valueAt F.1 (vertex κ x) = (j.subsetVal a).1)
    {q : Q} (hq : q ≤ p) : q ∈ (j.value a).val ↔
    Holds j.T (memEval (0 : Fin 3) 1 2) ![j.seed,j.image F,j.checked x] q := by
  let z : Fin 3 → W := ![j.subsetVal a,F,j.ord x]
  have hv := j.elementary (isValue (0 : Fin 3) 1 2) z ((realize_isValue j.source.transitive z 0 1 2).2 h.symm)
  have H := holds_iff_at ((holds_allSets _ _ _).1 hv j.seed) hq
  let f : Fin 3 → Fin 3 ⊕ Unit := ![.inr (),.inl 1,.inl 2]
  let a' := addArg (j.image ∘ z) j.seed
  apply H.trans
  apply (holds_relabel (T := j.T) (memEval (0 : Fin 3) 1 2) f a' q).trans
  apply forces_congr _ _ _ Fin.elim0 Fin.elim0 _ _ (fun i => i.elim0)
  intro i
  fin_cases i
  · exact Name.forcesEq_refl _ _
  · exact Name.forcesEq_refl _ _
  · exact Name.forcesEq_mono hq (j.fixed x _)

theorem monotone {a b : j.algebra} (hab : a ≤ b) {q : Q} (hq : q ≤ p)
    (h : q ∈ (j.value a).val) : q ∈ (j.value b).val := by
  let z : Fin 2 → W := ![j.subsetVal a,j.subsetVal b]
  have H := j.elementary (isSubset (0 : Fin 2) 1) z ((realize_isSubset j.source.transitive z 0 1).2 (fun y hy => by
    obtain ⟨x,hx,rfl⟩ := mem_subsetCode.1 hy; exact mem_subsetCode.2 ⟨x,hab hx,rfl⟩))
  unfold isSubset allIn at H
  exact ((holds_allSets _ _ _).1 H j.seed) q hq h

theorem compl {a : j.algebra} {q : Q} (hq : q ≤ p) : q ∈ (j.value aᶜ).val ↔ ∀ r ≤ q, r ∉ (j.value a).val := by
  let z : Fin 3 → W := ![j.subsetVal aᶜ,j.k,j.subsetVal a]
  let φ : Fml (Fin 3) := allSets fun t x => (isMem x (t 0)).iff (isMem x (t 1) ⊓ (isMem x (t 2)).not)
  have hφ : φ.Realize z := by
    rw [show φ = _ from rfl,realize_allSets]; intro y
    simp only [Language.Formula.realize_iff,Language.Formula.realize_inf,Language.Formula.realize_not,realize_isMem,
      extend,Sum.elim_inl,Sum.elim_inr]
    change _ ∈ subsetCode (vertex κ) (a.1)ᶜ ↔ _ ∈ subsetCode (vertex κ) univ ∧ _ ∉ subsetCode (vertex κ) a.1
    rw [show a.1ᶜ = (univ : Set _) \ a.1 by ext; simp,subsetCode_diff ordinalValue_injective,ZFSet.mem_diff]
  have H := holds_iff_at ((holds_allSets _ _ _).1 (j.elementary φ z hφ) j.seed) hq
  exact H.trans ((holds_inf _ _ _ q).trans (and_iff_right (Name.forcesMem_mono hq j.moved)))

private def someRow : Fml (Fin 3) := exIn 0 fun t x => (memEval (0 : Fin 3) 1 2).relabel ![t 1,t 2,x]

/-- A forced cover by a short family has a ground index on a dense set of conditions. -/
theorem cover {μ : Cardinal.{u}} (hμ : μ ≤ κ) (hW : ClosedSequences W μ)
    {J : Type u} (hJ : #J < μ) (f : J → j.algebra) (a : j.algebra) (ha : a.1 ⊆ ⋃ i, (f i).1)
    {q : Q} (hq : q ≤ p) (h : q ∈ (j.value a).val) : ∃ r ≤ q, ∃ i, r ∈ (j.value (f i)).val := by
  let δ := (#J).ord
  have hδ : δ < μ.ord := Cardinal.ord_lt_ord.2 hJ
  obtain ⟨e⟩ : Nonempty (δ.toType ≃ J) := Cardinal.eq.mp (mk_ord_toType _)
  let t := Ordinal.principalSegToType (hδ.trans_le (Cardinal.ord_le_ord.2 hμ))
  let F : W := ⟨_,hW δ hδ (fun i => subsetCode (vertex κ) (f (e i)).1) (fun i => (f (e i)).2)⟩
  let z : Fin 3 → W := ![j.subsetVal a,j.ord t.top,F]
  let φ : Fml (Fin 3) := allIn 0 fun l y => someRow.relabel ![l 1,y,l 2]
  have hφ : φ.Realize z := by
    rw [show φ = _ from rfl,realize_allIn j.source.transitive]; intro y hy
    rw [Language.Formula.realize_relabel,someRow,realize_exIn j.source.transitive]
    obtain ⟨x,hx,rfl⟩ := mem_subsetCode.1 hy
    obtain ⟨i,hi⟩ := mem_iUnion.1 (ha hx)
    let k := e.symm i
    refine ⟨vertex κ (t k),ordinalValue_mem.2 (t.lt_top k),?_⟩
    rw [Language.Formula.realize_relabel,realize_memEval j.source.transitive]
    change vertex κ x ∈ valueAt F.1 (vertex κ (t k))
    rw [show vertex κ (t k) = ordinalValue k from ordinalValue_principal t k]
    change vertex κ x ∈ valueAt (graph ordinalValue _) (ordinalValue k)
    rw [valueAt_graph ordinalValue_injective]; exact mem_subsetCode.2 ⟨x,by simpa [k] using hi,rfl⟩
  have H := ((holds_allSets _ _ _).1 (j.elementary φ z hφ) j.seed) q hq h
  let v : Fin 3 → Fin 3 ⊕ Unit := ![.inl 1,.inr (),.inl 2]
  let ρ := addArg (j.image ∘ z) j.seed
  have Hb := (holds_relabel (T := j.T) someRow v ρ q).1 H
  obtain ⟨r,hr,y,hy,Hr⟩ := (holds_exIn (0 : Fin 3) _ (ρ ∘ v) q).1 Hb q le_rfl
  have hcheck := Name.forcesMem_congr (Name.forcesEq_refl _ _) (Name.forcesEq_mono (hr.trans hq) (j.fixed t.top _)) hy
  obtain ⟨s,hs,b,hb,he⟩ := Name.dense_check_eq hcheck r le_rfl
  obtain ⟨x,hx,rfl⟩ := mem_ordinalValue_iff.1 hb
  obtain ⟨k,rfl⟩ := t.mem_range_of_rel_top hx
  let f' : Fin 3 → Fin 3 ⊕ Unit := ![.inl 1,.inl 2,.inr ()]
  have Hr' := (holds_relabel (T := j.T) (memEval (0 : Fin 3) 1 2) f' (addArg (ρ ∘ v) y) r).1 Hr
  have hargs (i : Fin 3) : ((addArg (ρ ∘ v) y ∘ f') i).1.ForcesEq ((![j.seed,j.image F,j.checked (t k)] : Fin 3 → j.T) i).1 s := by
    fin_cases i
    · exact Name.forcesEq_refl _ _
    · exact Name.forcesEq_refl _ _
    · exact he
  have hrow := (forces_congr (memEval (0 : Fin 3) 1 2) _ _ Fin.elim0 Fin.elim0 _ hargs (fun i => i.elim0)).1
    (forces_mono _ _ _ _ hs Hr')
  refine ⟨s,hs.trans hr,e k,(j.row_eval F _ (t k) ?_ (hs.trans (hr.trans hq))).2 hrow⟩
  rw [show vertex κ (t k) = ordinalValue k from ordinalValue_principal t k]; exact valueAt_graph ordinalValue_injective k

end ForcedEmbedding
end
end Forcing
