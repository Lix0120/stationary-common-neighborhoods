import StationaryPH.Forcing.InnerTruth
import StationaryPH.Forcing.InnerCollapse

namespace Forcing.ForcedEmbedding
open Set FirstOrder Cardinal SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {P Q : Type u} [Preorder P] [Preorder Q] [OrderTop Q] {W : Set ZFSet.{u}} {κ : Cardinal.{u}} {H : Name Q}
variable {w : P → ZFSet.{u}} {j : ForcedEmbedding W κ Q ⊤} {m : PosetIn W w}

private def memVar (i : Fin 2) : setLanguage.BoundedFormula (Fin 2) 1 :=
  .rel .mem ![.var (.inr 0),.var (.inl i)]

private def subF (i k : Fin 2) : Fml (Fin 2) := .all ((memVar i).imp (memVar k))

private theorem internal_subset {a b : internalNames W w} {p : P} (tr : Transitive W)
    (sub : ∀ z : internalNames W w, ∀ t ≤ p, z.1.ForcesMem a.1 t → z.1.ForcesMem b.1 t) : a.1.ForcesSubset b.1 p := by
  intro z s hs hz
  apply Name.forcesMem_of_dense
  intro q hq
  obtain ⟨u,hu,i,hi,he⟩ := Name.forcesMem_iff.1 hz q hq
  have hchild (a : internalNames W w) (i : a.1.index) : (a.1.child i).code w ∈ W := by
    rcases a with ⟨⟨I,as,ds⟩,ma⟩
    exact hereditaryNames_of_transitive W w tr I as ds ma i
  let y : internalNames W w := ⟨a.1.child i,hchild a i⟩
  have hy : y.1.ForcesMem a.1 u := Name.forcesMem_iff.2 (fun t ht => ⟨t,le_rfl,i,ht.trans hi,Name.forcesEq_refl _ _⟩)
  exact ⟨u,hu,Name.forcesMem_congr (Name.forcesEq_symm he) (Name.forcesEq_refl _ _) (sub y u (hu.trans (hq.trans hs)) hy)⟩

private theorem valid_snoc (f : Fin 2 → j.T) {q : Q} (hf : ∀ i, j.Valid m (f i) q) (z : j.T) (hz : j.Valid m z q) :
    ∀ i, j.Valid m (Sum.elim f (Fin.snoc (Fin.elim0 : Fin 0 → j.T) z) i) q := by
  rintro (i|i)
  · exact hf i
  · fin_cases i; exact hz

private theorem memVar_local (g : j.GenericName (j.innerCarrier m) H) (hw : Function.Injective w)
    (ord : ∀ p q, w q ⊆ w p ↔ p ≤ q) (f : Fin 2 → j.T) {q : Q} (hf : ∀ i, j.Valid m (f i) q) (i : Fin 2) (z : j.T) (hz : j.Valid m z q) :
    j.locallyInner m H (memVar i) f (Fin.snoc (Fin.elim0 : Fin 0 → j.T) z) q ↔ j.LMem m H z (f i) q := by
  let v : Fin 2 → Fin 2 ⊕ Fin 1 := ![.inr 0,.inl i]
  have h := local_atom g hw ord (memVar i) (isMem (0 : Fin 2) 1) v f (Fin.snoc Fin.elim0 z) q
    (valid_snoc f hf z hz) (fun _ _ => Iff.rfl)
  have e : (Sum.elim f (Fin.snoc (Fin.elim0 : Fin 0 → j.T) z)) ∘ v = ![z,f i] := by funext k; fin_cases k <;> rfl
  rw [e] at h; exact h

private theorem subF_local (g : j.GenericName (j.innerCarrier m) H) (hw : Function.Injective w)
    (ord : ∀ p q, w q ⊆ w p ↔ p ≤ q) (f : Fin 2 → j.T) {q : Q} (hf : ∀ i, j.Valid m (f i) q) (i k : Fin 2) :
    j.locallyInner m H (subF i k) f Fin.elim0 q ↔
      ∀ t ≤ q, ∀ z : j.T, j.Valid m z t → j.LMem m H z (f i) t → j.LMem m H z (f k) t := by
  have old (s) (hs : s ≤ q) (i) := Valid.mono j m hs (hf i)
  have vv : ∀ z, j.Valid m (Sum.elim f (Fin.elim0 : Fin 0 → j.T) z) q := fun z => by rcases z with i|i; exact hf i; exact i.elim0
  rw [subF,g.locallyInner_all hw ord _ f Fin.elim0 q vv]
  constructor
  · intro h t ht z hz hm
    have hi := (g.locallyInner_imp hw ord _ _ f _ t (valid_snoc f (old t ht) z hz)).1 (h t ht z hz)
    exact (memVar_local g hw ord f (old t ht) k z hz).1 (hi t le_rfl ((memVar_local g hw ord f (old t ht) i z hz).2 hm))
  · intro h t ht z hz
    apply (g.locallyInner_imp hw ord _ _ f _ t (valid_snoc f (old t ht) z hz)).2
    intro s hs hi
    have sq := hs.trans ht
    exact (memVar_local g hw ord f (old s sq) k z (Valid.mono j m hs hz)).2 (h s sq z (Valid.mono j m hs hz) ((memVar_local g hw ord f (old s sq) i z (Valid.mono j m hs hz)).1 hi))

/-- Extensionality for equality and membership decided by the second generic filter. -/
theorem GenericName.local_extensionality (g : j.GenericName (j.innerCarrier m) H) (hw : Function.Injective w)
    (ord : ∀ p q, w q ⊆ w p ↔ p ≤ q) (a b : j.T) (q : Q) (ha : j.Valid m a q) (hb : j.Valid m b q) :
    j.LEq m H a b q ↔ ∀ t ≤ q, ∀ z : j.T, j.Valid m z t → (j.LMem m H z a t ↔ j.LMem m H z b t) := by
  let f : Fin 2 → j.T := ![a,b]
  have valid : ∀ i, j.Valid m (f i) q := by intro i; fin_cases i; exact ha; exact hb
  have hvalid : ∀ i, j.Valid m (Sum.elim f (Fin.elim0 : Fin 0 → j.T) i) q := fun i => by rcases i with k|k; exact valid k; exact k.elim0
  let E := InnerAssertion.full (isEq (0 : Fin 2) 1)
  let U (i k : Fin 2) := InnerAssertion.full (subF i k)
  have cast {f : (Fin 2 ⊕ Fin 0) → internalNames W w} {p : P} (i k : Fin 2) :
      (U i k).Realized f p ↔ ∀ z : internalNames W w, ∀ t ≤ p, z.1.ForcesMem (f (.inl i)).1 t → z.1.ForcesMem (f (.inl k)).1 t := Iff.rfl
  have src₁ (f : (Fin 2 ⊕ Fin 0) → internalNames W w) (p : P) (h : E.Realized f p) : (U 0 1).Realized f p :=
    (cast 0 1).2 (fun z t ht => Name.forcesMem_congr (Name.forcesEq_refl z.1 t) (Name.forcesEq_mono ht h))
  have src₂ (f : (Fin 2 ⊕ Fin 0) → internalNames W w) (p : P) (h : E.Realized f p) : (U 1 0).Realized f p :=
    (cast 1 0).2 (fun z t ht => Name.forcesMem_congr (Name.forcesEq_refl z.1 t) (Name.forcesEq_symm (Name.forcesEq_mono ht h)))
  have src₃ (f : (Fin 2 ⊕ Fin 0) → internalNames W w) (p : P) (x : (U 0 1).Realized f p) (y : (U 1 0).Realized f p) : E.Realized f p :=
    Name.forcesEq_of_mem_iff fun z t ht => ⟨internal_subset j.source.transitive ((cast 0 1).1 x) z t ht,internal_subset j.source.transitive ((cast 1 0).1 y) z t ht⟩
  constructor
  · intro h t ht z hz
    exact ⟨(subF_local g hw ord f valid 0 1).1 (g.rule_one hw ord E (U 0 1) src₁ hvalid h) t ht z hz,
      (subF_local g hw ord f valid 1 0).1 (g.rule_one hw ord E (U 1 0) src₂ hvalid h) t ht z hz⟩
  · intro h
    exact g.rule_two hw ord (U 0 1) (U 1 0) E src₃ hvalid
      ((subF_local g hw ord f valid 0 1).2 fun t ht z hz => (h t ht z hz).1)
      ((subF_local g hw ord f valid 1 0).2 fun t ht z hz => (h t ht z hz).2)

end
end Forcing.ForcedEmbedding
