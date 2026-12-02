import StationaryPH.Forcing.InternalDistributivity
import StationaryPH.Forcing.CheckedForcing

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {P : Type u} [Preorder P] [OrderTop P] {w : P → ZFSet.{u}}

namespace InternalDescent

/-- Separation on the product of two sets in V. -/
theorem separatePairs {β : Type} (m : ZFCMinus V) (a b : V) (φ : Fml (Unit ⊕ (Unit ⊕ β))) (ρ : β → V) :
    ∃ c : V, c.1 ⊆ ZFSet.prod a.1 b.1 ∧ ∀ x y : V, x.1 ∈ a.1 → y.1 ∈ b.1 →
      (ZFSet.pair x.1 y.1 ∈ c.1 ↔ φ.Realize (relationEnv x y ρ)) := by
  let ψ : Fml (Unit ⊕ (Bool ⊕ β)) := exIn (.inr (.inl false)) fun j x => exIn (j (.inr (.inl true))) fun k y =>
    isPair (k (j (.inl ()))) (k x) y ⊓ applyRelation φ (k x) y (fun i => k (j (.inr (.inr i))))
  let θ := Sum.elim (Bool.rec a b) ρ
  let pred (z : ZFSet.{u}) := ∃ x y : V, x.1 ∈ a.1 ∧ y.1 ∈ b.1 ∧ z = ZFSet.pair x.1 y.1 ∧ φ.Realize (relationEnv x y ρ)
  have hm := m.toSeparation.sep_mem m.transitive ψ θ (m.prod_mem a.2 b.2) pred (by
    intro z _
    simp only [ψ,realize_exIn m.transitive,Language.Formula.realize_inf,realize_isPair m.transitive,
      realize_applyRelation,extend,Sum.elim_inl,Sum.elim_inr]
    exact ⟨fun ⟨x,hx,y,hy,he,h⟩ => ⟨⟨x,m.transitive a.2 hx⟩,⟨y,m.transitive b.2 hy⟩,hx,hy,he,h⟩,
      fun ⟨x,y,hx,hy,he,h⟩ => ⟨x.1,hx,y.1,hy,he,h⟩⟩)
  refine ⟨⟨_,hm⟩,fun _ hz => (ZFSet.mem_sep.1 hz).1,?_⟩
  intro x y hx hy; rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_,x',y',_,_,he,h⟩
    obtain ⟨h₁,h₂⟩ := ZFSet.pair_inj.1 he
    exact (Subtype.ext h₁ : x = x') ▸ (Subtype.ext h₂ : y = y') ▸ h
  · exact fun h => ⟨ZFSet.pair_mem_prod.2 ⟨hx,hy⟩,x,y,hx,hy,rfl,h⟩

private def entryF {α : Type} (x y n d o t p : α) : Fml α :=
  exSets fun j z => isPair z (j x) (j y) ⊓ checkForcing (isMem (Sum.inr () : Unit ⊕ Unit) (.inl ())) z
    (j d) (j o) (j t) (j p) (fun _ => j n)

private theorem realize_entryF {α : Type} (m : PosetIn V w) (v : ZFCMinus V) (hw : Function.Injective w)
    (ρ : α → V) (x y n d o t p : α) (τ : internalNames V w) (q : P)
    (hn : (ρ n).1 = τ.1.code w) (hd : (ρ d).1 = ZFSet.range w) (ho : (ρ o).1 = orderCode w)
    (ht : (ρ t).1 = w ⊤) (hp : (ρ p).1 = w q) :
    (entryF x y n d o t p).Realize ρ ↔ (check (ZFSet.pair (ρ x).1 (ρ y).1)).ForcesMem τ.1 q := by
  rw [entryF,realize_exSets]
  simp only [Language.Formula.realize_inf,realize_isPair v.transitive,extend,Sum.elim_inl,Sum.elim_inr]
  have hh (z : V) := realize_checkForcing m v hw (isMem (Sum.inr () : Unit ⊕ Unit) (.inl ()))
    (Sum.inr ()) (Sum.inl d) (Sum.inl o) (Sum.inl t) (Sum.inl p) (fun _ => Sum.inl n)
    (extend ρ z) (fun _ => τ) q hd ho ht hp (fun _ => hn)
  constructor
  · rintro ⟨z,he,h⟩; exact he ▸ (hh z).1 h
  · intro h; let z : V := ⟨_,v.pairCode_mem (ρ x).2 (ρ y).2⟩
    exact ⟨z,rfl,(hh z).2 h⟩

private def someValueF {α : Type} (x a n d o t p : α) : Fml α :=
  exIn a fun j y => entryF (j x) y (j n) (j d) (j o) (j t) (j p)

private theorem realize_someValueF {α : Type} (m : PosetIn V w) (v : ZFCMinus V) (hw : Function.Injective w)
    (ρ : α → V) (x a n d o t p : α) (τ : internalNames V w) (q : P)
    (hn : (ρ n).1 = τ.1.code w) (hd : (ρ d).1 = ZFSet.range w) (ho : (ρ o).1 = orderCode w)
    (ht : (ρ t).1 = w ⊤) (hp : (ρ p).1 = w q) :
    (someValueF x a n d o t p).Realize ρ ↔ ∃ y ∈ (ρ a).1, (check (ZFSet.pair (ρ x).1 y)).ForcesMem τ.1 q := by
  rw [someValueF,realize_exIn v.transitive]
  apply exists_congr; intro y
  exact ⟨fun ⟨hy,h⟩ => ⟨hy,(realize_entryF m v hw (extend ρ ⟨y,v.transitive (ρ a).2 hy⟩) (.inl x) (.inr ())
      (.inl n) (.inl d) (.inl o) (.inl t) (.inl p) τ q hn hd ho ht hp).1 h⟩,
    fun ⟨hy,h⟩ => ⟨hy,(realize_entryF m v hw (extend ρ ⟨y,v.transitive (ρ a).2 hy⟩) (.inl x) (.inr ())
      (.inl n) (.inl d) (.inl o) (.inl t) (.inl p) τ q hn hd ho ht hp).2 h⟩⟩

/-- A condition decides a graph entry at x or forces that no possible entry in a occurs. -/
def Decides (τ : Name P) (a x : ZFSet.{u}) (p : P) : Prop :=
  (∃ y ∈ a, (check (ZFSet.pair x y)).ForcesMem τ p) ∨
    ∀ q ≤ p, ¬∃ y ∈ a, (check (ZFSet.pair x y)).ForcesMem τ q

theorem decides_lower (τ : Name P) (a x : ZFSet.{u}) : IsLowerSet {p | Decides τ a x p} := by
  rintro q p hq (⟨y,hy,h⟩|hn)
  · exact Or.inl ⟨y,hy,Name.forcesMem_mono hq h⟩
  · exact Or.inr fun r hr => hn r (hr.trans hq)

theorem decides_dense (τ : Name P) (a x : ZFSet.{u}) (p : P) : ∃ q ≤ p, Decides τ a x q := by
  by_cases h : ∃ q ≤ p, ∃ y ∈ a, (check (ZFSet.pair x y)).ForcesMem τ q
  · obtain ⟨q,hq,e⟩ := h; exact ⟨q,hq,Or.inl e⟩
  · exact ⟨p,le_rfl,Or.inr fun q hq e => h ⟨q,hq,e⟩⟩

private def decidesF {α : Type} (x a n d o t p : α) : Fml α :=
  someValueF x a n d o t p ⊔ allBelow d o p fun j q =>
    (someValueF (j x) (j a) (j n) (j d) (j o) (j t) q).not

private theorem realize_decidesF {α : Type} (m : PosetIn V w) (v : ZFCMinus V) (hw : Function.Injective w)
    (ρ : α → V) (x a n d o t p : α) (τ : internalNames V w) (q : P)
    (hn : (ρ n).1 = τ.1.code w) (hd : (ρ d).1 = ZFSet.range w) (ho : (ρ o).1 = orderCode w)
    (ht : (ρ t).1 = w ⊤) (hp : (ρ p).1 = w q) :
    (decidesF x a n d o t p).Realize ρ ↔ Decides τ.1 (ρ a).1 (ρ x).1 q := by
  rw [decidesF,Language.Formula.realize_sup,realize_someValueF m v hw ρ _ _ _ _ _ _ _ τ q hn hd ho ht hp,
    realize_allBelow hw v m ρ _ _ _ q hd ho hp]
  apply or_congr Iff.rfl
  apply forall_congr'; intro r; apply forall_congr'; intro _
  rw [Language.Formula.realize_not]
  exact not_congr (realize_someValueF m v hw (extend ρ ⟨w r,m.conditions r⟩) (.inl x) (.inl a) (.inl n)
    (.inl d) (.inl o) (.inl t) (.inr ()) τ r hn hd ho ht rfl)

private abbrev params (m : PosetIn V w) (τ : internalNames V w) (a : V) : Fin 5 → V :=
  ![a,⟨τ.1.code w,τ.2⟩,⟨ZFSet.range w,m.carrier⟩,⟨orderCode w,m.order⟩,⟨w ⊤,m.conditions ⊤⟩]

theorem deciding_relation (m : PosetIn V w) (v : ZFCMinus V) (hw : Function.Injective w)
    (d a : V) (τ : internalNames V w) :
    ∃ R : V, ∀ x : V, x.1 ∈ d.1 → ∀ p : P, ZFSet.pair x.1 (w p) ∈ R.1 ↔ Decides τ.1 a.1 x.1 p := by
  let par (i : Fin 5) : Unit ⊕ (Unit ⊕ Fin 5) := .inr (.inr i)
  let φ := decidesF (.inl ()) (par 0) (par 1) (par 2) (par 3) (par 4) (.inr (.inl ()))
  obtain ⟨R,_,hR⟩ := separatePairs v d ⟨_,m.carrier⟩ φ (params m τ a)
  refine ⟨R,fun x hx p => (hR x ⟨w p,m.conditions p⟩ hx (ZFSet.mem_range.2 ⟨p,rfl⟩)).trans ?_⟩
  exact realize_decidesF m v hw _ _ _ _ _ _ _ _ τ p rfl rfl rfl rfl rfl

theorem entry_relation (m : PosetIn V w) (v : ZFCMinus V) (hw : Function.Injective w)
    (d a : V) (τ : internalNames V w) (p : P) :
    ∃ L : V, L.1 ⊆ ZFSet.prod d.1 a.1 ∧ ∀ x y : V, x.1 ∈ d.1 → y.1 ∈ a.1 →
      (ZFSet.pair x.1 y.1 ∈ L.1 ↔ (check (ZFSet.pair x.1 y.1)).ForcesMem τ.1 p) := by
  let par (i : Fin 5) : Unit ⊕ (Unit ⊕ (Unit ⊕ Fin 5)) := .inr (.inr (.inr i))
  let φ := entryF (.inl ()) (.inr (.inl ())) (par 1) (par 2) (par 3) (par 4) (.inr (.inr (.inl ())))
  let θ := Sum.elim (fun _ : Unit => (⟨w p,m.conditions p⟩ : V)) (params m τ a)
  obtain ⟨L,hL,he⟩ := separatePairs v d a φ θ
  refine ⟨L,hL,fun x y hx hy => (he x y hx hy).trans ?_⟩
  exact realize_entryF m v hw _ _ _ _ _ _ _ _ τ p rfl rfl rfl rfl rfl

end InternalDescent
end
end Forcing.SetFormula
