import StationaryPH.Forcing.EqualityFormula
import StationaryPH.Forcing.Evaluation

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {P : Type u} [Preorder P] {M : Set ZFSet.{u}} {w : P → ZFSet.{u}}

theorem pair_mem_orderCode (hw : Function.Injective w) (q p : P) :
    ZFSet.pair (w q) (w p) ∈ orderCode w ↔ q ≤ p :=
  val_mem_subsetCode (prodCode_injective hw hw) (a := (q,p))

namespace EqualityFormula

private theorem answer_iff (hw : Function.Injective w) {g : ZFSet.{u}} (rev : Bool)
    (b : Name P) (x : ZFSet.{u}) (q : P) :
    Answer rev (ZFSet.range w) (orderCode w) g (b.code w) x (w q) ↔
    ∃ r ≤ q, ∃ j : b.index, r ≤ b.condition j ∧
      (if rev then tag ((b.child j).code w) x (w r) else tag x ((b.child j).code w) (w r)) ∈ g := by
  constructor
  · rintro ⟨y,t,hb,s,hs,hq,ht,hg⟩
    obtain ⟨r,rfl⟩ := ZFSet.mem_range.1 hs
    obtain ⟨j,hy,he⟩ := Name.exists_tag_of_pair_mem_code w b hb
    exact ⟨r,(pair_mem_orderCode hw r q).1 hq,j,(pair_mem_orderCode hw r _).1 (he ▸ ht),hy ▸ hg⟩
  · rintro ⟨r,hq,j,hj,hg⟩
    exact ⟨_,_,b.pair_mem_code w j,w r,ZFSet.mem_range.2 ⟨r,rfl⟩,
      (pair_mem_orderCode hw r q).2 hq,(pair_mem_orderCode hw r _).2 hj,hg⟩

private theorem side_iff (hw : Function.Injective w) {g : ZFSet.{u}} (rev : Bool)
    (a b : Name P) (p : P) :
    Side rev (ZFSet.range w) (orderCode w) g (a.code w) (b.code w) (w p) ↔
    ∀ (i : a.index) (q : P), q ≤ p → q ≤ a.condition i →
      Answer rev (ZFSet.range w) (orderCode w) g (b.code w) ((a.child i).code w) (w q) := by
  constructor
  · intro h i q hq hi
    exact h _ _ (a.pair_mem_code w i) _ (ZFSet.mem_range.2 ⟨q,rfl⟩)
      ((pair_mem_orderCode hw q p).2 hq) ((pair_mem_orderCode hw q _).2 hi)
  · rintro h x t ht s hs hsp hst
    obtain ⟨i,rfl,rfl⟩ := Name.exists_tag_of_pair_mem_code w a ht
    obtain ⟨q,rfl⟩ := ZFSet.mem_range.1 hs
    exact h i q ((pair_mem_orderCode hw q p).1 hsp) ((pair_mem_orderCode hw q _).1 hst)

theorem Valid.forcesEq (hw : Function.Injective w) {g : ZFSet.{u}} (hg : Valid (ZFSet.range w) (orderCode w) g)
    (a b : Name P) (p : P) (h : tag (a.code w) (b.code w) (w p) ∈ g) : a.ForcesEq b p := by
  induction a generalizing b p with | mk I a s ih =>
    cases b with | mk J b t =>
      let A := Name.mk I a s
      let B := Name.mk J b t
      obtain ⟨hl,hr⟩ := hg _ _ _ h
      constructor
      · intro i q hq hs
        obtain ⟨r,hr,j,hj,hg⟩ := (answer_iff hw false B _ q).1 ((side_iff hw false A B p).1 hl i q hq hs)
        exact ⟨r,hr,j,hj,ih i (b j) r hg⟩
      · intro j q hq ht
        obtain ⟨r,hr,i,hi,hg⟩ := (answer_iff hw true A _ q).1 ((side_iff hw true B A p).1 hr j q hq ht)
        exact ⟨r,hr,i,hi,ih i (b j) r hg⟩

private def answerAt {α : Type} (rev : Bool) (d o g b z : α) : Fml α :=
  exSets fun i x => exSets fun j q => isPair (j (i z)) (j x) q ⊓
    answer rev (j (i d)) (j (i o)) (j (i g)) (j (i b)) (j x) q

private theorem realize_answerAt {α : Type} (hM : Transitive M) (ρ : α → M) (rev : Bool) (d o g b z : α) :
    (answerAt rev d o g b z).Realize ρ ↔ ∃ x q : M, (ρ z).1 = ZFSet.pair x.1 q.1 ∧
      Answer rev (ρ d).1 (ρ o).1 (ρ g).1 (ρ b).1 x.1 q.1 := by
  simp only [answerAt,realize_exSets,Language.Formula.realize_inf,realize_isPair hM,realize_answer hM,
    extend,Sum.elim_inl,Sum.elim_inr]

/-- Collect one relation for all the required answers at children of a fixed name. -/
private theorem collect_answers (modM : ZFCMinus M) (rev : Bool) (d o b B : M) :
    ∃ g : M, Valid d.1 o.1 g.1 ∧ ∀ x ∈ B.1, ∀ q ∈ d.1,
      (∃ h : M, Valid d.1 o.1 h.1 ∧ Answer rev d.1 o.1 h.1 b.1 x q) →
      Answer rev d.1 o.1 g.1 b.1 x q := by
  let φ : Fml (Unit ⊕ (Unit ⊕ Fin 3)) :=
    valid (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inl ())) ⊓
    answerAt rev (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr 2)) (Sum.inl ())
  let R (z g : M) := Valid d.1 o.1 g.1 ∧ ∃ x q : M, z.1 = ZFSet.pair x.1 q.1 ∧ Answer rev d.1 o.1 g.1 b.1 x.1 q.1
  obtain ⟨C,hC,H⟩ := modM.partial_collection φ ![d,o,b] ⟨_,modM.prod_mem B.2 d.2⟩ R
    (fun x y => by simp only [φ,R,Language.Formula.realize_inf,realize_valid modM.transitive,
      realize_answerAt modM.transitive,Sum.elim_inl,Sum.elim_inr]; rfl)
  have hg : Valid d.1 o.1 (⋃₀ C.1) := Valid.union (fun g hg => by
    obtain ⟨_,_,h,_⟩ := H ⟨g,modM.transitive C.2 hg⟩ hg
    exact h)
  refine ⟨⟨_,modM.union_mem C.2⟩,hg,?_⟩
  rintro x hx q hq ⟨g,hg,ha⟩
  let z : M := ⟨ZFSet.pair x q,modM.pairCode_mem (modM.transitive B.2 hx) (modM.transitive d.2 hq)⟩
  obtain ⟨j,hj,_,x',q',he,hr⟩ := hC z (ZFSet.pair_mem_prod.2 ⟨hx,hq⟩)
    ⟨g,hg,⟨x,modM.transitive B.2 hx⟩,⟨q,modM.transitive d.2 hq⟩,rfl,ha⟩
  obtain ⟨hx',hq'⟩ := ZFSet.pair_inj.1 he
  exact (hx' ▸ hq' ▸ hr).mono (fun _ h => ZFSet.mem_sUnion_of_mem h hj)

omit [Preorder P] in
private theorem child_bound (w : P → ZFSet.{u}) (a : Name P) (i : a.index) :
    (a.child i).code w ∈ ⋃₀ (⋃₀ (a.code w)) :=
  ZFSet.mem_sUnion_of_mem (ZFSet.mem_singleton.2 rfl)
    (ZFSet.mem_sUnion_of_mem (ZFSet.mem_pair.2 (Or.inl rfl) :
      ({(a.child i).code w} : ZFSet) ∈ ZFSet.pair ((a.child i).code w) (w (a.condition i))) (a.pair_mem_code w i))

theorem exists_valid (hw : Function.Injective w) (modM : ZFCMinus M) (m : PosetIn M w)
    (a b : Name P) (p : P) (ha : a.code w ∈ M) (hb : b.code w ∈ M) (hf : a.ForcesEq b p) :
    ∃ g : M, Valid (ZFSet.range w) (orderCode w) g.1 ∧ tag (a.code w) (b.code w) (w p) ∈ g.1 := by
  induction a generalizing b p with | mk I a s ih =>
    cases b with | mk J b t =>
      let A := Name.mk I a s
      let B := Name.mk J b t
      let d : M := ⟨ZFSet.range w,m.carrier⟩
      let o : M := ⟨orderCode w,m.order⟩
      let X : M := ⟨_,modM.union_mem (modM.union_mem ha)⟩
      let Y : M := ⟨_,modM.union_mem (modM.union_mem hb)⟩
      obtain ⟨L,lvalid,hL⟩ := collect_answers modM false d o ⟨B.code w,hb⟩ X
      obtain ⟨R,rvalid,hR⟩ := collect_answers modM true d o ⟨A.code w,ha⟩ Y
      let g := L.1 ∪ R.1
      have hsubL : L.1 ⊆ g := fun _ hz => ZFSet.mem_union.2 (Or.inl hz)
      have hsubR : R.1 ⊆ g := fun _ hz => ZFSet.mem_union.2 (Or.inr hz)
      have hg : Valid d.1 o.1 g := by
        intro x y p hp
        rcases ZFSet.mem_union.1 hp with h | h
        · exact ⟨((lvalid _ _ _ h).1).mono hsubL,((lvalid _ _ _ h).2).mono hsubL⟩
        · exact ⟨((rvalid _ _ _ h).1).mono hsubR,((rvalid _ _ _ h).2).mono hsubR⟩
      have hl : Side false d.1 o.1 g (A.code w) (B.code w) (w p) := by
        apply (side_iff hw false A B p).2
        intro i q hq hs
        obtain ⟨r,hr,j,hj,heq⟩ := hf.1 i q hq hs
        obtain ⟨h,hv,he⟩ := ih i (b j) r (modM.transitive X.2 (child_bound w A i))
          (modM.transitive Y.2 (child_bound w B j)) heq
        have ans := (answer_iff hw (g := h.1) false B ((a i).code w) q).2 ⟨r,hr,j,hj,he⟩
        exact (hL _ (child_bound w A i) (w q) (ZFSet.mem_range.2 ⟨q,rfl⟩) ⟨h,hv,ans⟩).mono hsubL
      have hr : Side true d.1 o.1 g (B.code w) (A.code w) (w p) := by
        apply (side_iff hw true B A p).2
        intro j q hq ht
        obtain ⟨r,hr,i,hi,heq⟩ := hf.2 j q hq ht
        obtain ⟨h,hv,he⟩ := ih i (b j) r (modM.transitive X.2 (child_bound w A i))
          (modM.transitive Y.2 (child_bound w B j)) heq
        have ans := (answer_iff hw (g := h.1) true A ((b j).code w) q).2 ⟨r,hr,i,hi,he⟩
        exact (hR _ (child_bound w B j) (w q) (ZFSet.mem_range.2 ⟨q,rfl⟩) ⟨h,hv,ans⟩).mono hsubR
      exact ⟨⟨_,modM.insert_mem (modM.pairCode_mem (modM.pairCode_mem ha hb) (m.conditions p))
        (union_mem_model modM.separationReplacement L.2 R.2)⟩,hg.insert_tag hl hr,ZFSet.mem_insert _ _⟩

/-- One formula for forced equality in every transitive model. -/
def eqF {α : Type} (d o a b p : α) : Fml α :=
  exSets fun i g => valid (i d) (i o) g ⊓ inGraph g (i a) (i b) (i p)

theorem realize_eqF {α : Type} (hw : Function.Injective w) (modM : ZFCMinus M) (m : PosetIn M w)
    (ρ : α → M) (d o x y t : α) (hd : (ρ d).1 = ZFSet.range w) (ho : (ρ o).1 = orderCode w)
    (a b : Name P) (p : P) (ha : (ρ x).1 = a.code w) (hb : (ρ y).1 = b.code w) (hp : (ρ t).1 = w p) :
    (eqF d o x y t).Realize ρ ↔ a.ForcesEq b p := by
  simp only [eqF,realize_exSets,Language.Formula.realize_inf,realize_valid modM.transitive,
    realize_inGraph modM.transitive,extend,Sum.elim_inl,Sum.elim_inr,hd,ho,ha,hb,hp]
  exact ⟨fun ⟨_,h,hp'⟩ => h.forcesEq hw a b p hp',exists_valid hw modM m a b p (ha ▸ (ρ x).2) (hb ▸ (ρ y).2)⟩

end EqualityFormula
end
end Forcing.SetFormula
