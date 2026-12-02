import StationaryPH.Iteration.TreeIsomorphism
import StationaryPH.Iteration.PairedGeneric

namespace Threading.Material
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {α : Type}

private def readsF (q k i x : α) : Fml α := exSets fun j t =>
  isPair t (j k) (j i) ⊓ hasEdge (j q) t (j x)

private theorem readsF_iff (W : ZFCMinus M) (ρ : α → M) (q k i x : α) : (readsF q k i x).Realize ρ ↔
    Levy.tag (ρ k).1 (ρ i).1 (ρ x).1 ∈ (ρ q).1 := by
  simp only [readsF,realize_exSets,Language.Formula.realize_inf,realize_isPair W.transitive,realize_hasEdge W.transitive,extend,Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun ⟨t,he,h⟩ => by simpa only [Levy.tag,← he] using h,fun h => ⟨⟨_,W.pairCode_mem (ρ k).2 (ρ i).2⟩,rfl,h⟩⟩

private def markF (p zero b : α) : Fml α := exSets fun i s => exSets fun j t =>
  isPair (j (i p)) (j s) t ⊓ hasEdge (j s) (j (i zero)) (j (i b))

private theorem markF_iff (W : ZFCMinus M) (ρ : α → M) (p e b : α) {r t : ZFSet.{u}}
    (hp : (ρ p).1 = ZFSet.pair r t) (he : (ρ e).1 = ∅) : (markF p e b).Realize ρ ↔ mark (ρ b).1 ∈ r := by
  simp only [markF,realize_exSets,Language.Formula.realize_inf,realize_isPair W.transitive,realize_hasEdge W.transitive,extend,Sum.elim_inl,Sum.elim_inr,hp,he,ZFSet.pair_inj]
  constructor
  · rintro ⟨x,y,⟨hx,_⟩,hh⟩; exact hx.symm ▸ hh
  · intro hh
    have hx : r ∈ M := W.transitive (W.transitive (hp ▸ (ρ p).2) (ZFSet.mem_pair.2 (Or.inl rfl))) (ZFSet.mem_singleton.2 rfl)
    have hy : t ∈ M := W.transitive (W.transitive (hp ▸ (ρ p).2) (ZFSet.mem_pair.2 (Or.inr rfl))) (ZFSet.mem_pair.2 (Or.inr rfl))
    exact ⟨⟨r,hx⟩,⟨t,hy⟩,⟨rfl,rfl⟩,hh⟩

def levelF (q k n a : α) : Fml α := allIn n fun j i =>
  ((isMem i (j a)) ⊔ isEq i (j a)).iff (exIn (j k) fun l x => readsF (l (j q)) (l (j k)) (l i) x)

def heightF (p q k n e : α) : Fml α := allIn k fun j b => (markF (j p) (j e) b).iff
  (exIn (j n) fun l i => exIn (l (j k)) fun r x =>
    isMem (r (l b)) x ⊓ readsF (r (l (j q))) (r (l (j k))) (r i) x)

variable {μ κ : Cardinal.{u}} {A : Type u} [AddCommGroup A]
private abbrev I (μ : Cardinal.{u}) := μ.ord.toType
private abbrev K (κ : Cardinal.{u}) := κ.ord.toType

private theorem ex_range {J : Type u} (v : J → ZFSet.{u}) (P : ZFSet.{u} → Prop) :
    (∃ x ∈ ZFSet.range v, P x) ↔ ∃ j, P (v j) :=
  ⟨fun ⟨_,h,hp⟩ => by obtain ⟨j,rfl⟩ := ZFSet.mem_range.1 h; exact ⟨j,hp⟩,fun ⟨j,h⟩ => ⟨_,ZFSet.mem_range.2 ⟨j,rfl⟩,h⟩⟩

private theorem all_range {J : Type u} (v : J → ZFSet.{u}) (P : ZFSet.{u} → Prop) :
    (∀ x ∈ ZFSet.range v, P x) ↔ ∀ j, P (v j) :=
  ⟨fun h j => h _ (ZFSet.mem_range.2 ⟨j,rfl⟩),fun h _ hz => by obtain ⟨j,rfl⟩ := ZFSet.mem_range.1 hz; exact h j⟩

theorem levelF_iff (W : ZFCMinus M) (ρ : α → M) (q k n a : α) (f : Levy.Embedding.Fn μ κ) (i : I μ)
    (hq : (ρ q).1 = Levy.Embedding.coordinateCode f) (hk : (ρ k).1 = Levy.ordinalSet κ) (hn : (ρ n).1 = Levy.ordinalSet μ)
    (hi : (ρ a).1 = ordinalValue i) : (levelF q k n a).Realize ρ ↔ f.dom = Iic i := by
  simp only [levelF,realize_allIn W.transitive,Language.Formula.realize_iff,Language.Formula.realize_sup,
    realize_isMem,realize_isEq,realize_exIn W.transitive,readsF_iff W,extend,Sum.elim_inl,Sum.elim_inr,
    hq,hk,hn,hi,exists_prop,Levy.ordinalSet,all_range,ex_range,ordinalValue_mem,ordinalValue_injective.eq_iff,Levy.Embedding.entry_iff]
  constructor
  · intro h; ext j; exact ⟨fun hj => ((h j).2 ⟨f.value ⟨j,hj⟩,hj,rfl⟩).elim le_of_lt Eq.le,fun hj => ((h j).1 (lt_or_eq_of_le hj)).choose_spec.choose⟩
  · intro h j
    constructor
    · intro x
      have hj : j ∈ f.dom := h ▸ x.elim le_of_lt Eq.le
      exact ⟨_,hj,rfl⟩
    · rintro ⟨x,hj,_⟩; exact lt_or_eq_of_le (show j ∈ Iic i from h ▸ hj)

theorem heightF_iff (W : ZFCMinus M) (ρ : α → M) (p q k n e : α) (c : A ↪ ZFSet.{u})
    (d : Paired (K κ) A) (f : Levy.Embedding.Fn μ κ) (hp : (ρ p).1 = pairedCode c d)
    (hq : (ρ q).1 = Levy.Embedding.coordinateCode f) (hk : (ρ k).1 = Levy.ordinalSet κ) (hn : (ρ n).1 = Levy.ordinalSet μ)
    (he : (ρ e).1 = ∅) : (heightF p q k n e).Realize ρ ↔ ∀ b, b < d.condition.height ↔ ∃ i : f.dom, b < f.value i := by
  have mark_iff (i : K κ) : mark (ordinalValue i) ∈ d.condition.code (entryCoding c) ↔ i < d.condition.height :=
    val_mem_subsetCode (entryCoding c).injective (a := Sum.inl i)
  have marksem (z : M) : (markF (.inl p) (.inl e) (.inr ())).Realize (extend ρ z) ↔ mark z.1 ∈ d.condition.code (entryCoding c) :=
    markF_iff W (extend ρ z) _ _ _ hp he
  simp only [heightF,realize_allIn W.transitive,Language.Formula.realize_iff,realize_exIn W.transitive,Language.Formula.realize_inf,
    realize_isMem,readsF_iff W,marksem,extend,Sum.elim_inl,Sum.elim_inr,hq,hk,hn,exists_prop,
    Levy.ordinalSet,all_range,ex_range,ordinalValue_mem,mark_iff,Levy.Embedding.entry_iff]
  constructor
  · intro h b; refine (h b).trans ?_
    exact ⟨fun ⟨i,x,hb,hi,heq⟩ => ⟨⟨i,hi⟩,heq.symm ▸ hb⟩,fun ⟨i,hb⟩ => ⟨i.1,f.value i,hb,i.2,rfl⟩⟩
  · intro h b; refine (h b).trans ?_
    exact ⟨fun ⟨i,hb⟩ => ⟨i.1,f.value i,hb,i.2,rfl⟩,fun ⟨i,x,hb,hi,heq⟩ => ⟨⟨i,hi⟩,heq.symm ▸ hb⟩⟩

end
end Threading.Material
