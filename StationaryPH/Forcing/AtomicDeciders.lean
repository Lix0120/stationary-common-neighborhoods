import StationaryPH.Forcing.AtomicDefinitions

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {P : Type u} [Preorder P] {M : Set ZFSet.{u}} {w : P → ZFSet.{u}} {α : Type}

def allBelow (d o p : α) (φ : Body α) : Fml α := allIn d fun i q => (hasEdge (i o) q (i p)).imp (φ i q)
def exBelow (d o p : α) (φ : Body α) : Fml α := (allBelow d o p fun i q => (φ i q).not).not

theorem realize_allBelow (hw : Function.Injective w) (modM : ZFCMinus M) (m : PosetIn M w)
    (ρ : α → M) (d o t : α) (p : P) (hd : (ρ d).1 = ZFSet.range w) (ho : (ρ o).1 = orderCode w)
    (hp : (ρ t).1 = w p) (φ : Body α) :
    (allBelow d o t φ).Realize ρ ↔ ∀ q ≤ p, (φ Sum.inl (Sum.inr ())).Realize (extend ρ ⟨w q,m.conditions q⟩) := by
  simp only [allBelow,realize_allIn modM.transitive,Language.Formula.realize_imp,realize_hasEdge modM.transitive,
    extend,Sum.elim_inl,Sum.elim_inr,ho,hp]
  constructor
  · intro H q hq
    exact H (w q) (hd ▸ ZFSet.mem_range.2 ⟨q,rfl⟩) ((pair_mem_orderCode hw q p).2 hq)
  · intro H z hz ht
    obtain ⟨q,rfl⟩ := ZFSet.mem_range.1 (hd ▸ hz)
    exact H q ((pair_mem_orderCode hw q p).1 ht)

theorem realize_exBelow (hw : Function.Injective w) (modM : ZFCMinus M) (m : PosetIn M w)
    (ρ : α → M) (d o t : α) (p : P) (hd : (ρ d).1 = ZFSet.range w) (ho : (ρ o).1 = orderCode w)
    (hp : (ρ t).1 = w p) (φ : Body α) :
    (exBelow d o t φ).Realize ρ ↔ ∃ q ≤ p, (φ Sum.inl (Sum.inr ())).Realize (extend ρ ⟨w q,m.conditions q⟩) := by
  simp only [exBelow,Language.Formula.realize_not,realize_allBelow hw modM m ρ d o t p hd ho hp,
    not_forall,exists_prop,not_not]

abbrev TagVars (α : Type) := (α ⊕ Unit) ⊕ Unit
abbrev TagBody (α : Type) := (α → TagVars α) → TagVars α → TagVars α → Fml (TagVars α)

def exTag (b : α) (φ : TagBody α) : Fml α :=
  exSets fun i x => exSets fun j t => hasEdge (j (i b)) (j x) t ⊓ φ (j ∘ i) (j x) t

theorem realize_exTag (modM : ZFCMinus M) (m : PosetIn M w) (ρ : α → M) (y : α) (b : Name P)
    (hb : (ρ y).1 = b.code w) (φ : TagBody α) :
    (exTag y φ).Realize ρ ↔ ∃ j : b.index, (φ (Sum.inl ∘ Sum.inl) (Sum.inl (Sum.inr ())) (Sum.inr ())).Realize
      (extend (extend ρ ⟨(b.child j).code w,(coordinates_mem modM.transitive (hb ▸ (ρ y).2) (b.pair_mem_code w j)).1⟩)
        ⟨w (b.condition j),m.conditions _⟩) := by
  simp only [exTag,realize_exSets,Language.Formula.realize_inf,realize_hasEdge modM.transitive,
    extend,Sum.elim_inl,Sum.elim_inr,hb]
  constructor
  · rintro ⟨x,t,h,H⟩
    obtain ⟨j,hx,ht⟩ := Name.exists_tag_of_pair_mem_code w b h
    exact ⟨j,by simpa only [show (⟨(b.child j).code w,_⟩ : M) = x from Subtype.ext hx,
      show (⟨w (b.condition j),m.conditions _⟩ : M) = t from Subtype.ext ht] using H⟩
  · rintro ⟨j,H⟩
    exact ⟨_,_,b.pair_mem_code w j,H⟩

/-- A tag of b with condition t and child x such that p ≤ t and p forces a = x. -/
def matchingTag (d o a b p : α) : Fml α := exTag b fun i x t =>
  hasEdge (i o) (i p) t ⊓ EqualityFormula.eqF (i d) (i o) (i a) x (i p)

theorem realize_matchingTag (hw : Function.Injective w) (modM : ZFCMinus M) (m : PosetIn M w)
    (ρ : α → M) (d o x y t : α) (hd : (ρ d).1 = ZFSet.range w) (ho : (ρ o).1 = orderCode w)
    (a b : Name P) (p : P) (ha : (ρ x).1 = a.code w) (hb : (ρ y).1 = b.code w) (hp : (ρ t).1 = w p) :
    (matchingTag d o x y t).Realize ρ ↔ ∃ j : b.index, p ≤ b.condition j ∧ a.ForcesEq (b.child j) p := by
  rw [matchingTag,realize_exTag modM m ρ y b hb]
  apply exists_congr; intro j
  rw [Language.Formula.realize_inf,realize_hasEdge modM.transitive]
  refine and_congr ?_ ?_
  · change ZFSet.pair (ρ t).1 (w (b.condition j)) ∈ (ρ o).1 ↔ _
    rw [hp,ho,pair_mem_orderCode hw]
  · apply EqualityFormula.realize_eqF hw modM m <;> first | exact hd | exact ho | exact ha | exact hp | rfl

def memF (d o a b p : α) : Fml α := allBelow d o p fun i q =>
  exBelow (i d) (i o) q fun j r => matchingTag (j (i d)) (j (i o)) (j (i a)) (j (i b)) r

theorem realize_memF (hw : Function.Injective w) (modM : ZFCMinus M) (m : PosetIn M w)
    (ρ : α → M) (d o x y t : α) (hd : (ρ d).1 = ZFSet.range w) (ho : (ρ o).1 = orderCode w)
    (a b : Name P) (p : P) (ha : (ρ x).1 = a.code w) (hb : (ρ y).1 = b.code w) (hp : (ρ t).1 = w p) :
    (memF d o x y t).Realize ρ ↔ a.ForcesMem b p := by
  cases b with | mk J b s =>
    rw [memF,realize_allBelow hw modM m _ _ _ _ p hd ho hp]
    change (∀ q, q ≤ p → _) ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ j, r ≤ s j ∧ a.ForcesEq (b j) r
    apply forall_congr'; intro q; apply forall_congr'; intro _
    rw [realize_exBelow hw modM m (extend ρ ⟨w q,m.conditions q⟩) (.inl d) (.inl o) (.inr ()) q hd ho rfl]
    apply exists_congr; intro r; apply and_congr_right; intro _
    apply realize_matchingTag hw modM m (a := a) (b := .mk J b s) (p := r) <;> first | exact hd | exact ho | exact ha | exact hb | rfl

def noMatch (d o a b p : α) : Fml α := allBelow d o p fun i q => (matchingTag (i d) (i o) (i a) (i b) q).not

theorem realize_noMatch (hw : Function.Injective w) (modM : ZFCMinus M) (m : PosetIn M w)
    (ρ : α → M) (d o x y t : α) (hd : (ρ d).1 = ZFSet.range w) (ho : (ρ o).1 = orderCode w)
    (a b : Name P) (p : P) (ha : (ρ x).1 = a.code w) (hb : (ρ y).1 = b.code w) (hp : (ρ t).1 = w p) :
    (noMatch d o x y t).Realize ρ ↔ ∀ r ≤ p, ∀ j : b.index, r ≤ b.condition j → ¬ a.ForcesEq (b.child j) r := by
  rw [noMatch,realize_allBelow hw modM m _ _ _ _ p hd ho hp]
  apply forall_congr'; intro r; apply forall_congr'; intro _
  rw [Language.Formula.realize_not,realize_matchingTag hw modM m (extend ρ ⟨w r,m.conditions r⟩) (.inl d) (.inl o) (.inl x) (.inl y) (.inr ()) hd ho a b r ha hb rfl]
  simp

def differs (d o a b p : α) : Fml α := exTag a fun i x t =>
  hasEdge (i o) (i p) t ⊓ noMatch (i d) (i o) x (i b) (i p)

theorem realize_differs (hw : Function.Injective w) (modM : ZFCMinus M) (m : PosetIn M w)
    (ρ : α → M) (d o x y t : α) (hd : (ρ d).1 = ZFSet.range w) (ho : (ρ o).1 = orderCode w)
    (a b : Name P) (p : P) (ha : (ρ x).1 = a.code w) (hb : (ρ y).1 = b.code w) (hp : (ρ t).1 = w p) :
    (differs d o x y t).Realize ρ ↔ ∃ i : a.index, p ≤ a.condition i ∧
      ∀ r ≤ p, ∀ j : b.index, r ≤ b.condition j → ¬ (a.child i).ForcesEq (b.child j) r := by
  rw [differs,realize_exTag modM m ρ x a ha]
  apply exists_congr; intro i
  rw [Language.Formula.realize_inf,realize_hasEdge modM.transitive]
  refine and_congr ?_ ?_
  · change ZFSet.pair (ρ t).1 (w (a.condition i)) ∈ (ρ o).1 ↔ _
    rw [hp,ho,pair_mem_orderCode hw]
  · apply realize_noMatch hw modM m (a := a.child i) (b := b) (p := p) <;> first | exact hd | exact ho | exact hb | exact hp | rfl

theorem PosetIn.subset_mem_of_formula (m : PosetIn M w) (modM : ZFCMinus M)
    {β : Type} (φ : Fml (Unit ⊕ β)) (ρ : β → M) (s : Set P)
    (H : ∀ p : P, φ.Realize (Sum.elim (fun _ => ⟨w p,m.conditions p⟩) ρ) ↔ p ∈ s) :
    subsetCode w s ∈ M := by
  have h := modM.toSeparation.sep_mem modM.transitive φ ρ m.carrier (fun z => z ∈ subsetCode w s)
    (by
      intro z hz
      obtain ⟨p,hp⟩ := ZFSet.mem_range.1 hz
      have he : (⟨w p,m.conditions p⟩ : M) = z := Subtype.ext hp
      constructor
      · intro h
        exact mem_subsetCode.2 ⟨p,(H p).1 (he ▸ h),hp⟩
      · intro h
        obtain ⟨q,hq,hq'⟩ := mem_subsetCode.1 h
        have eq' : (⟨w q,m.conditions q⟩ : M) = z := Subtype.ext hq'
        exact eq' ▸ (H q).2 hq)
  have he : (ZFSet.range w).sep (fun z => z ∈ subsetCode w s) = subsetCode w s := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_sep]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨p,_,he⟩ := mem_subsetCode.1 h
    exact ZFSet.mem_range.2 ⟨p,he⟩
  exact he ▸ h

/-- Separation for the two dense sets in the atomic truth lemma. -/
theorem PosetIn.atomicDefinability (m : PosetIn M w) (modM : ZFCMinus M) (hw : Function.Injective w) :
    AtomicDefinability M w := by
  constructor
  · intro a ha b hb
    let ρ : Fin 4 → M := ![⟨ZFSet.range w,m.carrier⟩,⟨orderCode w,m.order⟩,⟨a.code w,ha⟩,⟨b.code w,hb⟩]
    let φ : Fml (Unit ⊕ Fin 4) := matchingTag (.inr 0) (.inr 1) (.inr 2) (.inr 3) (.inl ()) ⊔
      noMatch (.inr 0) (.inr 1) (.inr 2) (.inr 3) (.inl ())
    apply m.subset_mem_of_formula modM φ ρ
    intro p
    rw [show φ = _ from rfl,Language.Formula.realize_sup]
    cases b with | mk J b t =>
      exact or_congr (realize_matchingTag hw modM m _ _ _ _ _ _ rfl rfl a (.mk J b t) p rfl rfl rfl)
        (realize_noMatch hw modM m _ _ _ _ _ _ rfl rfl a (.mk J b t) p rfl rfl rfl)
  · intro a ha b hb
    let ρ : Fin 4 → M := ![⟨ZFSet.range w,m.carrier⟩,⟨orderCode w,m.order⟩,⟨a.code w,ha⟩,⟨b.code w,hb⟩]
    let φ : Fml (Unit ⊕ Fin 4) := EqualityFormula.eqF (.inr 0) (.inr 1) (.inr 2) (.inr 3) (.inl ()) ⊔
      (differs (.inr 0) (.inr 1) (.inr 2) (.inr 3) (.inl ()) ⊔ differs (.inr 0) (.inr 1) (.inr 3) (.inr 2) (.inl ()))
    apply m.subset_mem_of_formula modM φ ρ
    intro p
    simp only [φ,Language.Formula.realize_sup]
    cases a with | mk I a s =>
      cases b with | mk J b t =>
        let A := Name.mk I a s
        let B := Name.mk J b t
        refine or_congr (EqualityFormula.realize_eqF hw modM m _ _ _ _ _ _ rfl rfl A B p rfl rfl rfl) (or_congr
          (realize_differs hw modM m _ _ _ _ _ _ rfl rfl A B p rfl rfl rfl) ?_)
        rw [realize_differs hw modM m _ _ _ _ _ _ rfl rfl B A p rfl rfl rfl]
        apply exists_congr; intro j; apply and_congr_right; intro _
        apply forall_congr'; intro r; apply forall_congr'; intro _
        apply forall_congr'; intro i; apply forall_congr'; intro _
        exact not_congr ⟨Name.forcesEq_symm,Name.forcesEq_symm⟩

end
end Forcing.SetFormula
