import StationaryPH.Forcing.WeakModelNames

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {P : Type u} {A B : Type}

/-- A binary operation defined in M by a membership formula with parameters. -/
structure DefinableOperation (M : Set ZFSet.{u}) (F : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) where
  Param : Type
  params : Param → M
  formula : Fml (Unit ⊕ (Unit ⊕ (Unit ⊕ Param)))
  realizes : ∀ x y z : M, formula.Realize (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) (Sum.elim (fun _ => z) params))) ↔
    z.1 = F x.1 y.1
  closed : ∀ {x y}, x ∈ M → y ∈ M → F x y ∈ M

namespace DefinableOperation
variable {F : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} (op : DefinableOperation M F)

private def applyOp (x y z : A) (d : op.Param → A) : Fml A :=
  op.formula.relabel (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) (Sum.elim (fun _ => z) d)))

private theorem realize_applyOp (ρ : A → M) (x y z : A) (d : op.Param → A) (hd : ρ ∘ d = op.params) :
    (op.applyOp x y z d).Realize ρ ↔ (ρ z).1 = F (ρ x).1 (ρ y).1 := by
  rw [applyOp,Language.Formula.realize_relabel,← op.realizes]
  apply iff_of_eq; congr 1; funext i; rcases i with _ | (_ | (_ | i)) <;> try rfl
  exact congrFun hd i

def ofFormula (h : OperationFormula M F) : DefinableOperation M F where
  Param := Empty
  params := Empty.elim
  formula := h.formula (Sum.inr (Sum.inr (Sum.inl ()))) (Sum.inl ()) (Sum.inr (Sum.inl ()))
  realizes := fun _ _ _ => h.realize _ _ _ _
  closed := h.closed

def left : DefinableOperation M (fun x _ => x) where
  Param := Empty
  params := Empty.elim
  formula := isEq (Sum.inr (Sum.inr (Sum.inl ()))) (Sum.inl ())
  realizes := fun _ _ _ => realize_isEq _ _ _
  closed := fun h _ => h

def right : DefinableOperation M (fun _ y => y) where
  Param := Empty
  params := Empty.elim
  formula := isEq (Sum.inr (Sum.inr (Sum.inl ()))) (Sum.inr (Sum.inl ()))
  realizes := fun _ _ _ => realize_isEq _ _ _
  closed := fun _ h => h

def constant {c : ZFSet.{u}} (hc : c ∈ M) : DefinableOperation M (fun _ _ => c) where
  Param := Unit
  params := fun _ => ⟨c,hc⟩
  formula := isEq (Sum.inr (Sum.inr (Sum.inl ()))) (Sum.inr (Sum.inr (Sum.inr ())))
  realizes := fun _ _ _ => realize_isEq _ _ _
  closed := fun _ _ => hc

def comp {L R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} (l : DefinableOperation M L) (r : DefinableOperation M R) :
    DefinableOperation M (fun x y => F (L x y) (R x y)) where
  Param := op.Param ⊕ (l.Param ⊕ r.Param)
  params := Sum.elim op.params (Sum.elim l.params r.params)
  formula :=
    let e := fun x => Sum.inr (Sum.inr (Sum.inr x))
    exSets fun i a => exSets fun j b =>
      l.applyOp (j (i (Sum.inl ()))) (j (i (Sum.inr (Sum.inl ())))) (j a)
        (fun p => j (i (e (Sum.inr (Sum.inl p))))) ⊓
      r.applyOp (j (i (Sum.inl ()))) (j (i (Sum.inr (Sum.inl ())))) b
        (fun p => j (i (e (Sum.inr (Sum.inr p))))) ⊓
      op.applyOp (j a) b (j (i (Sum.inr (Sum.inr (Sum.inl ()))))) (fun p => j (i (e (Sum.inl p))))
  realizes := by
    intro x y z
    let ρ := Sum.elim (fun _ : Unit => x) (Sum.elim (fun _ : Unit => y)
      (Sum.elim (fun _ : Unit => z) (Sum.elim op.params (Sum.elim l.params r.params))))
    simp only [realize_exSets,Language.Formula.realize_inf]
    have H (a b : M) := l.realize_applyOp (extend (extend ρ a) b) (Sum.inl (Sum.inl (Sum.inl ())))
      (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))) (Sum.inl (Sum.inr ()))
      (fun p => Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))))) rfl
    have R' (a b : M) := r.realize_applyOp (extend (extend ρ a) b) (Sum.inl (Sum.inl (Sum.inl ())))
      (Sum.inl (Sum.inl (Sum.inr (Sum.inl ())))) (Sum.inr ())
      (fun p => Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))))) rfl
    have O (a b : M) := op.realize_applyOp (extend (extend ρ a) b) (Sum.inl (Sum.inr ())) (Sum.inr ())
      (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ())))))
      (fun p => Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))) rfl
    constructor
    · rintro ⟨a,b,⟨ha,hb⟩,hz⟩
      exact ((O a b).1 hz).trans (congrArg₂ F ((H a b).1 ha) ((R' a b).1 hb))
    · intro he
      let a : M := ⟨_,l.closed x.2 y.2⟩
      let b : M := ⟨_,r.closed x.2 y.2⟩
      exact ⟨a,b,⟨(H a b).2 rfl,(R' a b).2 rfl⟩,(O a b).2 he⟩
  closed := fun hx hy => op.closed (l.closed hx hy) (r.closed hx hy)

private def hasOutput (hM : ZFCMinus M) (g p z : A) (d : op.Param → A) : Fml A :=
  exSets fun i a => (coordOperation hM false).formula a (i p) (i p) ⊓
    exSets fun j c => hasEdge (j (i g)) (j a) c ⊓ op.applyOp (j (i p)) c (j (i z)) (j ∘ i ∘ d)

private theorem realize_hasOutput (hM : ZFCMinus M) (ρ : A → M) (g p z : A) (d : op.Param → A)
    (hd : ρ ∘ d = op.params) : (op.hasOutput hM g p z d).Realize ρ ↔
    ∃ c, ZFSet.pair (firstCoord (ρ p).1) c ∈ (ρ g).1 ∧ (ρ z).1 = F (ρ p).1 c := by
  simp only [hasOutput,realize_exSets,Language.Formula.realize_inf,(coordOperation hM false).realize,realize_hasEdge hM.transitive,
    extend,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨a,ha,c,hc,hz⟩
    have hf : a.1 = firstCoord (ρ p).1 := ha
    exact ⟨c.1,hf ▸ hc,(op.realize_applyOp (extend (extend ρ a) c) (Sum.inl (Sum.inl p)) (Sum.inr ()) (Sum.inl (Sum.inl z)) (Sum.inl ∘ Sum.inl ∘ d) hd).1 hz⟩
  · rintro ⟨c,hc,hz⟩
    let a : M := ⟨_,(coordOperation hM false).closed (ρ p).2 (ρ p).2⟩
    let c' : M := ⟨c,(coordinates_mem hM.transitive (ρ g).2 hc).2⟩
    exact ⟨a,rfl,c',hc,(op.realize_applyOp (extend (extend ρ a) c') (Sum.inl (Sum.inl p)) (Sum.inr ()) (Sum.inl (Sum.inl z)) (Sum.inl ∘ Sum.inl ∘ d) hd).2 hz⟩

private def partialF (hM : ZFCMinus M) (g : A) (d : op.Param → A) : Fml A :=
  allSets fun i x => allSets fun j y => (hasEdge (j (i g)) (j x) y).imp
    ((allIn y fun k z => exIn (k (j x)) fun l p => op.hasOutput hM (l (k (j (i g)))) p (l z) (l ∘ k ∘ j ∘ i ∘ d)) ⊓
      allIn (j x) fun k p => exIn (k y) fun l z => op.hasOutput hM (l (k (j (i g)))) (l p) z (l ∘ k ∘ j ∘ i ∘ d))

private def Partial (F : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (g : ZFSet.{u}) : Prop :=
  ∀ a y, ZFSet.pair a y ∈ g →
    (∀ z ∈ y, ∃ p ∈ a, ∃ c, ZFSet.pair (firstCoord p) c ∈ g ∧ z = F p c) ∧
    ∀ p ∈ a, ∃ z ∈ y, ∃ c, ZFSet.pair (firstCoord p) c ∈ g ∧ z = F p c

private theorem realize_partialF (hM : ZFCMinus M) (ρ : A → M) (g : A) (d : op.Param → A)
    (hd : ρ ∘ d = op.params) : (op.partialF hM g d).Realize ρ ↔ Partial F (ρ g).1 := by
  simp only [partialF,realize_allSets,Language.Formula.realize_imp,realize_hasEdge hM.transitive,
    Language.Formula.realize_inf,realize_allIn hM.transitive,realize_exIn hM.transitive]
  have H (x y z p : M) := op.realize_hasOutput hM (extend (extend (extend (extend ρ x) y) z) p)
    (Sum.inl (Sum.inl (Sum.inl (Sum.inl g)))) (Sum.inr ()) (Sum.inl (Sum.inr ()))
    (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ d) hd
  have H' (x y p z : M) := op.realize_hasOutput hM (extend (extend (extend (extend ρ x) y) p) z)
    (Sum.inl (Sum.inl (Sum.inl (Sum.inl g)))) (Sum.inl (Sum.inr ())) (Sum.inr ())
    (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ d) hd
  simp only [H,H',extend,Sum.elim_inl,Sum.elim_inr,exists_prop]
  exact ⟨fun hr a y he => hr ⟨a,(coordinates_mem hM.transitive (ρ g).2 he).1⟩
    ⟨y,(coordinates_mem hM.transitive (ρ g).2 he).2⟩ he,fun hr a y => hr a.1 y.1⟩

private theorem partial_sUnion {g : ZFSet.{u}} (h : ∀ c ∈ g, Partial F c) : Partial F (ZFSet.sUnion g) := by
  intro a y he
  obtain ⟨c,hc,he⟩ := ZFSet.mem_sUnion.1 he
  obtain ⟨h₁,h₂⟩ := h c hc a y he
  constructor
  · intro z hz
    obtain ⟨p,hp,b,hb,rfl⟩ := h₁ z hz
    exact ⟨p,hp,b,ZFSet.mem_sUnion_of_mem hb hc,rfl⟩
  · intro p hp
    obtain ⟨z,hz,b,hb,rfl⟩ := h₂ p hp
    exact ⟨_,hz,b,ZFSet.mem_sUnion_of_mem hb hc,rfl⟩

end DefinableOperation

/-- Recursion along the immediate subnames, with the indicated operation on each tag. -/
def nameRecursion (w : P → ZFSet.{u}) (F : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) : Name P → ZFSet.{u}
  | .mk _ c r => ZFSet.range (fun i => F (ZFSet.pair ((c i).code w) (w (r i))) (nameRecursion w F (c i)))

namespace DefinableOperation
variable {F : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} (op : DefinableOperation M F)

private theorem partial_eq (w : P → ZFSet.{u}) {g : ZFSet.{u}} (h : Partial F g) (τ : Name P)
    {y : ZFSet.{u}} (he : ZFSet.pair (τ.code w) y ∈ g) : y = nameRecursion w F τ := by
  induction τ generalizing y with
  | mk I c r ih =>
    obtain ⟨h₁,h₂⟩ := h _ _ he
    apply ZFSet.ext; intro z; rw [nameRecursion,ZFSet.mem_range]
    constructor
    · intro hz
      obtain ⟨p,hp,b,hb,rfl⟩ := h₁ z hz
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hp
      exact ⟨i,congrArg _ (ih i (by simpa only [firstCoord_pair] using hb)).symm⟩
    · rintro ⟨i,rfl⟩
      obtain ⟨z,hz,b,hb,rfl⟩ := h₂ _ (ZFSet.mem_range.2 ⟨i,rfl⟩)
      have eb := ih i (by simpa only [firstCoord_pair] using hb)
      change F (ZFSet.pair ((c i).code w) (w (r i))) (nameRecursion w F (c i)) ∈ y
      rw [← eb]; exact hz

include op in
private theorem partial_exists (hM : ZFCMinus M) (w : P → ZFSet.{u}) (τ : Name P) (hτ : τ.code w ∈ M) :
    ∃ g : M, Partial F g.1 ∧ ZFSet.pair (τ.code w) (nameRecursion w F τ) ∈ g.1 := by
  induction τ with
  | mk I c r ih =>
    let s : M := ⟨(Name.mk I c r).code w,hτ⟩
    let φ := op.partialF hM (Sum.inr (Sum.inl ())) (fun d => Sum.inr (Sum.inr d)) ⊓
      exSets (fun i a => (coordOperation hM false).formula a (i (Sum.inl ())) (i (Sum.inl ())) ⊓
        hasLabel (i (Sum.inr (Sum.inl ()))) a)
    let R (p g : M) := Partial F g.1 ∧ ∃ y, ZFSet.pair (firstCoord p.1) y ∈ g.1
    have H (p g : M) : φ.Realize (relationEnv p g op.params) ↔ R p g := by
      rw [show φ = _ from rfl,Language.Formula.realize_inf,op.realize_partialF hM (relationEnv p g op.params) (Sum.inr (Sum.inl ())) (fun d => Sum.inr (Sum.inr d)) rfl]
      apply and_congr_right; intro _
      simp only [realize_exSets,Language.Formula.realize_inf,(coordOperation hM false).realize,realize_hasLabel hM.transitive,
        relationEnv,extend,Sum.elim_inl,Sum.elim_inr]
      exact ⟨fun ⟨a,ha,y,hy⟩ => ⟨y,(show a.1 = firstCoord p.1 from ha) ▸ hy⟩,
        fun ⟨y,hy⟩ => ⟨⟨_,(coordOperation hM false).closed p.2 p.2⟩,rfl,y,hy⟩⟩
    obtain ⟨C,hC,hgood⟩ := strong_collection hM.transitive hM.toSeparation hM.toCollection φ op.params s R H (fun p hp => by
      obtain ⟨i,hi⟩ := ZFSet.mem_range.1 hp
      have htag : ZFSet.pair ((c i).code w) (w (r i)) ∈ s.1 := ZFSet.mem_range.2 ⟨i,rfl⟩
      obtain ⟨g,hg,hy⟩ := ih i ((coordinates_mem hM.transitive s.2 htag).1)
      exact ⟨g,hg,_,by rw [← hi]; simpa only [firstCoord_pair] using hy⟩)
    let g : M := ⟨ZFSet.sUnion C.1,hM.union_mem C.2⟩
    have hg : Partial F g.1 := partial_sUnion fun g hg => by
      obtain ⟨_,_,hr⟩ := hgood ⟨_,hM.transitive C.2 hg⟩ hg
      exact hr.1
    have witness (p : s.1.toSet) : ∃ y, ZFSet.pair (firstCoord p.1) y ∈ g.1 := by
      obtain ⟨u,hu,_,y,hy⟩ := hC ⟨p.1,hM.transitive s.2 p.2⟩ p.2
      exact ⟨y,ZFSet.mem_sUnion_of_mem hy hu⟩
    choose b hb using witness
    have uniq (p : s.1.toSet) (y : ZFSet.{u}) (hy : ZFSet.pair (firstCoord p.1) y ∈ g.1) : y = b p := by
      obtain ⟨i,hi⟩ := ZFSet.mem_range.1 p.2
      have he : firstCoord p.1 = (c i).code w := hi ▸ firstCoord_pair _ _
      exact (partial_eq w hg (c i) (he ▸ hy)).trans (partial_eq w hg (c i) (he ▸ hb p)).symm
    let f (p : s.1.toSet) : M := ⟨F p.1 (b p),op.closed (hM.transitive s.2 p.2) (coordinates_mem hM.transitive g.2 (hb p)).2⟩
    let ψ := op.hasOutput hM (Sum.inr (Sum.inr (Sum.inr ()))) (Sum.inl ()) (Sum.inr (Sum.inl ()))
      (fun d => Sum.inr (Sum.inr (Sum.inl d)))
    let params : op.Param ⊕ Unit → M := Sum.elim op.params (fun _ => g)
    have hf := replacement hM.transitive hM.toSeparation hM.toCollection ψ params s f (fun p z => by
      rw [show ψ = _ from rfl,op.realize_hasOutput hM (relationEnv ⟨p.1,hM.transitive s.2 p.2⟩ z params)
        (Sum.inr (Sum.inr (Sum.inr ()))) (Sum.inl ()) (Sum.inr (Sum.inl ())) (fun d => Sum.inr (Sum.inr (Sum.inl d))) rfl]
      exact ⟨fun ⟨a,ha,he⟩ => Subtype.ext (he.trans (congrArg _ (uniq p a ha))),fun he => ⟨b p,hb p,congrArg Subtype.val he⟩⟩)
    let y := ZFSet.range (fun p => (f p).1)
    have hval : y = nameRecursion w F (.mk I c r) := by
      apply ZFSet.ext; intro z; rw [nameRecursion,show y = _ from rfl,ZFSet.mem_range,ZFSet.mem_range]
      have E (i : I) (p : s.1.toSet) (he : ZFSet.pair ((c i).code w) (w (r i)) = p.1) :
          F (ZFSet.pair ((c i).code w) (w (r i))) (nameRecursion w F (c i)) = (f p).1 := by
        have ha : firstCoord p.1 = (c i).code w := he ▸ firstCoord_pair _ _
        exact congrArg₂ F he (partial_eq w hg (c i) (ha ▸ hb p)).symm
      constructor
      · rintro ⟨p,hp⟩
        obtain ⟨i,hi⟩ := ZFSet.mem_range.1 p.2; exact ⟨i,(E i p hi).trans hp⟩
      · rintro ⟨i,hi⟩
        let p : s.1.toSet := ⟨_,ZFSet.mem_range.2 ⟨i,rfl⟩⟩
        exact ⟨p,(E i p rfl).symm.trans hi⟩
    let g' : M := ⟨insert (ZFSet.pair s.1 y) g.1,hM.insert_mem (hM.pairCode_mem s.2 hf) g.2⟩
    refine ⟨g',?_,hval ▸ ZFSet.mem_insert_iff.2 (Or.inl rfl)⟩
    intro a z hz
    rcases ZFSet.mem_insert_iff.1 hz with h | h
    · obtain ⟨ha,hz⟩ := ZFSet.pair_inj.1 h
      subst a z
      constructor
      · intro t ht
        obtain ⟨p,hp⟩ := ZFSet.mem_range.1 ht
        exact ⟨p,p.2,b p,ZFSet.mem_insert_iff.2 (Or.inr (hb p)),hp.symm⟩
      · intro p hp
        let t : s.1.toSet := ⟨p,hp⟩
        exact ⟨_,ZFSet.mem_range.2 ⟨t,rfl⟩,b t,ZFSet.mem_insert_iff.2 (Or.inr (hb t)),rfl⟩
    · obtain ⟨h₁,h₂⟩ := hg a z h
      constructor
      · intro v hv; obtain ⟨p,hp,b,hb,rfl⟩ := h₁ v hv
        exact ⟨p,hp,b,ZFSet.mem_insert_iff.2 (Or.inr hb),rfl⟩
      · intro p hp; obtain ⟨v,hv,b,hb,rfl⟩ := h₂ p hp
        exact ⟨_,hv,b,ZFSet.mem_insert_iff.2 (Or.inr hb),rfl⟩

include op in
theorem nameRecursion_mem (hM : ZFCMinus M) (w : P → ZFSet.{u}) (τ : Name P) (hτ : τ.code w ∈ M) :
    nameRecursion w F τ ∈ M := by
  obtain ⟨g,_,he⟩ := op.partial_exists hM w τ hτ
  exact (coordinates_mem hM.transitive g.2 he).2

end DefinableOperation
end
end Forcing.SetFormula
