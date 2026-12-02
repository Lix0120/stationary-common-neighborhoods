import StationaryPH.Iteration.NodeFormula

namespace Collapse
open Set Cardinal FirstOrder Threading Threading.Material Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {μ κ : Cardinal.{u}} {A : Type u} [AddCommGroup A] (c : A ↪ ZFSet.{u})
variable {M : Set ZFSet.{u}} (hm : μ.IsRegular) (hr : κ.IsRegular) (le : μ ≤ κ)
private abbrev K (κ : Cardinal.{u}) := κ.ord.toType
abbrev tree := levels (A := A) hm.1 hr le

def nodeCode : Position (tree (A := A) hm hr le) ↪ ZFSet.{u} where
  toFun := prodCode (pairedCode c) Levy.Embedding.coordinateCode ∘ toProduct hm hr le
  inj' := (prodCode_injective (pairedCode_injective c) (fun _ _ h => le_antisymm ((Levy.Embedding.coordinateCode_subset _ _).1 (h ▸ fun _ h => h))
    ((Levy.Embedding.coordinateCode_subset _ _).1 (h.symm ▸ fun _ h => h)))).comp (toProduct _ _ _).injective

private theorem height_gt {a : K μ} (s : Iic a → K κ) (b : K κ) :
    b < heightOf hm.1 hr le s ↔ ∃ i, b < s i := by
  constructor
  · intro h; by_contra! hn; exact wellFounded_lt.not_lt_min {t : K κ | ∀ i, s i ≤ t} _ (show b ∈ {t : K κ | ∀ i, s i ≤ t} from hn) h
  · rintro ⟨i,hi⟩; exact hi.trans_le (le_heightOf _ _ _ s i)

private theorem exists_node (d : Paired (K κ) A) (q : Levy.Embedding.Fn μ κ) :
    (∃ p, toProduct hm hr le p = (d,q)) ↔
      ∃ a, q.dom = Iic a ∧ ∀ b, b < d.condition.height ↔ ∃ i : q.dom, b < q.value i := by
  constructor
  · rintro ⟨⟨a,t⟩,h⟩
    cases h
    exact ⟨a,rfl,fun b => t.eq_height ▸ height_gt hm hr le t.seq b⟩
  · rintro ⟨a,e,h⟩
    rcases q with ⟨D,hD,f⟩; change D = Iic a at e; subst D
    have eqh : d.condition.height = heightOf hm.1 hr le f := by
      apply le_antisymm
      · apply le_of_not_gt; intro ht
        exact (lt_irrefl _) ((height_gt hm hr le f _).2 ((h _).1 ht))
      · apply le_of_not_gt; intro ht
        exact (lt_irrefl _) ((h _).2 ((height_gt hm hr le f _).1 ht))
    exact ⟨⟨a,⟨f,d,eqh⟩⟩,rfl⟩

theorem nodeCode_range_mem (W : ZFCMinus M) (hμ : Levy.ordinalSet μ ∈ M) (hκ : Levy.ordinalSet κ ∈ M)
    (pairs : ZFSet.range (pairedCode (K := K κ) c) ∈ M) (funcs : ZFSet.range (Levy.Embedding.coordinateCode (ν := μ) (κ := κ)) ∈ M) :
    ZFSet.range (nodeCode c hm hr le) ∈ M := by
  let ρ : Fin 3 → M := ![⟨_,hμ⟩,⟨_,hκ⟩,⟨_,W.empty_mem⟩]
  let φ : Fml (Fin 2 ⊕ Fin 3) := (exIn (.inr 0) fun j a => levelF (j (.inl 1)) (j (.inr 1)) (j (.inr 0)) a) ⊓
    heightF (.inl 0) (.inl 1) (.inr 1) (.inr 0) (.inr 2)
  let r (d : Paired (K κ) A) (q : Levy.Embedding.Fn μ κ) := ∃ p, toProduct hm hr le p = (d,q)
  have R := W.relation_mem (pairedCode c) Levy.Embedding.coordinateCode pairs funcs r φ ρ (by
    intro d q
    unfold r; rw [exists_node hm hr le]
    change ((exIn _ _ ⊓ heightF _ _ _ _ _).Realize _) ↔ _
    rw [Language.Formula.realize_inf,realize_exIn W.transitive,heightF_iff W _ _ _ _ _ _ c d q rfl rfl rfl rfl rfl]
    constructor
    · rintro ⟨⟨y,hy,h⟩,he⟩; obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hy
      exact ⟨i,(levelF_iff W _ _ _ _ _ q i rfl rfl rfl rfl).1 h,he⟩
    · rintro ⟨i,hi,he⟩
      exact ⟨⟨_,ZFSet.mem_range.2 ⟨i,rfl⟩,(levelF_iff W _ _ _ _ _ q i rfl rfl rfl rfl).2 hi⟩,he⟩)
  have eq : subsetCode (prodCode (pairedCode c) Levy.Embedding.coordinateCode) {p | r p.1 p.2} = ZFSet.range (nodeCode c hm hr le) := by
    apply ZFSet.ext; intro z; rw [mem_subsetCode,ZFSet.mem_range]
    constructor
    · rintro ⟨⟨d,q⟩,⟨p,he⟩,rfl⟩; exact ⟨p,congrArg (prodCode (pairedCode c) Levy.Embedding.coordinateCode) he⟩
    · rintro ⟨p,rfl⟩; exact ⟨_,⟨p,rfl⟩,rfl⟩
  exact eq ▸ R

end
end Collapse
