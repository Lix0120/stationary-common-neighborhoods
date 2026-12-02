import StationaryPH.Forcing.ForcingTheorem

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {P : Type u} [Preorder P] [OrderTop P] {M : Set ZFSet.{u}} {w : P → ZFSet.{u}} {G : Set P}
variable {α : Type}

def nameOfValue (x : extension M w G) : internalNames M w := ⟨x.2.choose,x.2.choose_spec.1⟩
omit [Preorder P] [OrderTop P] in
theorem val_nameOfValue (x : extension M w G) : (nameOfValue x).1.val G = x.1 := x.2.choose_spec.2

theorem GenericOver.top_mem (gen : GenericOver M w G) (m : PosetIn M w) : ⊤ ∈ G := by
  obtain ⟨p,hp,_⟩ := gen.meets univ (by rw [← range_eq_subsetCode]; exact m.carrier) (fun p => ⟨p,le_rfl,trivial⟩)
  exact gen.up le_top hp

private theorem realize_eq_class {V W : Set ZFSet.{u}} (h : V = W) (ρ : α → V) (a : α → W)
    (ha : ∀ i, (ρ i).1 = (a i).1) (φ : Fml α) : φ.Realize ρ ↔ φ.Realize a := by
  subst W
  rw [show ρ = a from funext fun i => Subtype.ext (ha i)]

omit [OrderTop P] in
theorem PosetIn.truth_extension (m : PosetIn M w) (modM : ZFCMinus M) (hw : Function.Injective w)
    (gen : GenericOver M w G) (φ : Fml α) (ρ : α → extension M w G) (a : α → internalNames M w)
    (ha : ∀ i, (a i).1.val G = (ρ i).1) :
    φ.Realize ρ ↔ ∃ p ∈ G, Forces (internalNames M w) φ a Fin.elim0 p := by
  have h := m.forcingTheorem hw modM gen φ a Fin.elim0
  rw [Language.Formula.boundedFormula_realize_eq_realize] at h
  exact (realize_eq_class (interpretations_eq_extension M w G) (interpret _ G ∘ a) ρ ha φ).symm.trans h

omit [Preorder P] [OrderTop P] in
theorem range_groundElement (z : ZFSet.{u}) : ZFSet.range (groundElement z) = z := by
  apply ZFSet.ext; intro a; rw [ZFSet.mem_range]
  exact ⟨fun ⟨i,he⟩ => he ▸ ((equivShrink z.toSet).symm i).prop,fun ha =>
    ⟨equivShrink z.toSet ⟨a,ha⟩,by simp [groundElement]⟩⟩

/-- All values of the names in one ground-model set form a set in the extension. -/
theorem nameValues_mem (modM : ZFCMinus M) (m : PosetIn M w) (hw : Function.Injective w) (ht : ⊤ ∈ G)
    (C : M) (hC : ∀ x ∈ C.1, ∃ a : Name P, a.code w = x) :
    ∃ b : extension M w G, ∀ a : Name P, a.code w ∈ C.1 → a.val G ∈ b.1 := by
  let v := groundElement C.1
  have hv (i) : v i ∈ C.1 := ((equivShrink C.1.toSet).symm i).2
  let a (i) := (hC (v i) (hv i)).choose
  have he (i) : (a i).code w = v i := (hC _ (hv i)).choose_spec
  let b := Name.mk (Shrink.{u} C.1.toSet) a (fun _ => (⊤ : P))
  have hb : b.code w ∈ M := by
    have h := modM.termImage_mem (v := v) (show ZFSet.range v ∈ M from by change ZFSet.range (groundElement C.1) ∈ M; rw [range_groundElement]; exact C.2)
      (Term.pair .input (.param (m.conditions ⊤)))
    simpa only [b,Name.code,he] using h
  refine ⟨⟨b.val G,b,hb,rfl⟩,?_⟩
  intro τ hτ
  have H : τ.code w ∈ ZFSet.range v := by change τ.code w ∈ ZFSet.range (groundElement C.1); rw [range_groundElement]; exact hτ
  obtain ⟨i,hi⟩ := ZFSet.mem_range.1 H
  exact (b.mem_val_iff_tag G _).2 ⟨i,ht,Name.val_eq_of_code_eq w hw G ((he i).trans hi)⟩

private abbrev RowParams (α : Type) := α ⊕ Bool
private abbrev rowEnv (m : PosetIn M w) (ρ : α → internalNames M w) : RowParams α → M :=
  Sum.elim (fun i => ⟨(ρ i).1.code w,(ρ i).2⟩) (Bool.rec ⟨orderCode w,m.order⟩ ⟨ZFSet.range w,m.carrier⟩)

private def collectingFormula (φ : Fml (Unit ⊕ (Unit ⊕ α))) : Fml (Unit ⊕ (Unit ⊕ RowParams α)) :=
  let z := Sum.inl ()
  let y := Sum.inr (Sum.inl ())
  let param := fun (a : RowParams α) => Sum.inr (Sum.inr a)
  let d := param (Sum.inr true)
  let o := param (Sum.inr false)
  isName y d ⊓ exSets fun i x => exSets fun j p => isPair (j (i z)) (j x) p ⊓
    forcingFormula φ (Sum.elim (fun _ => j x) (Sum.elim (fun _ => j (i y)) (fun a => j (i (param (Sum.inl a))))))
      Fin.elim0 (j (i d)) (j (i o)) p

omit [OrderTop P] in
private theorem collect_iff (modM : ZFCMinus M) (m : PosetIn M w) (hw : Function.Injective w)
    (φ : Fml (Unit ⊕ (Unit ⊕ α))) (ρ : α → internalNames M w) (x : internalNames M w) (p : P)
    (z b : M) (hz : z.1 = ZFSet.pair (x.1.code w) (w p)) :
    (collectingFormula φ).Realize (Sum.elim (fun _ => z) (Sum.elim (fun _ => b) (rowEnv m ρ))) ↔
      ∃ y : internalNames M w, b.1 = y.1.code w ∧
        Forces (internalNames M w) φ (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) ρ)) Fin.elim0 p := by
  let env := Sum.elim (fun _ : Unit => z) (Sum.elim (fun _ : Unit => b) (rowEnv m ρ))
  simp only [collectingFormula,Language.Formula.realize_inf,realize_exSets,realize_isPair modM.transitive,
    extend,Sum.elim_inl,Sum.elim_inr,hz]
  constructor
  · rintro ⟨hn,a,q,he,H⟩
    obtain ⟨y,hy⟩ := (realize_isName modM m env (.inr (.inl ())) (.inr (.inr (.inr true))) rfl).1 hn
    obtain ⟨h₁,h₂⟩ := ZFSet.pair_inj.1 he
    refine ⟨y,hy,?_⟩
    apply (realize_forcingFormula hw modM m φ (extend (extend env a) q) _ Fin.elim0 _ _ (.inr ())
      (by rfl) (by rfl) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) ρ)) Fin.elim0 p ?_ (fun i => i.elim0) h₂.symm).1 H
    rintro (⟨⟩ | (⟨⟩ | i)); exact h₁.symm; exact hy; rfl
  · rintro ⟨y,hy,H⟩
    refine ⟨(realize_isName modM m env (.inr (.inl ())) (.inr (.inr (.inr true))) rfl).2 ⟨y,hy⟩,
      ⟨x.1.code w,x.2⟩,⟨w p,m.conditions p⟩,rfl,?_⟩
    apply (realize_forcingFormula hw modM m φ (extend (extend env ⟨x.1.code w,x.2⟩) ⟨w p,m.conditions p⟩) _ Fin.elim0 _ _ (.inr ())
      (by rfl) (by rfl) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) ρ)) Fin.elim0 p ?_ (fun i => i.elim0) rfl).2 H
    rintro (⟨⟩ | (⟨⟩ | i)); rfl; exact hy; rfl

set_option maxHeartbeats 3500000 in
/-- Collection in a generic extension of a transitive model of ZFC⁻. -/
theorem PosetIn.extension_collection (m : PosetIn M w) (modM : ZFCMinus M) (hw : Function.Injective w)
    (gen : GenericOver M w G) : Collection (extension M w G) := by
  constructor
  intro α φ ρ A total
  let a := nameOfValue A
  let σ := nameOfValue ∘ ρ
  let X := ZFSet.sUnion (ZFSet.sUnion (a.1.code w))
  have hX : X ∈ M := modM.union_mem (modM.union_mem a.2)
  let R (z b : M) := (collectingFormula φ).Realize (Sum.elim (fun _ => z) (Sum.elim (fun _ => b) (rowEnv m σ)))
  obtain ⟨C,hC,hgood⟩ := modM.partial_collection (collectingFormula φ) (rowEnv m σ)
    ⟨_,modM.prod_mem hX m.carrier⟩ R (fun _ _ => Iff.rfl)
  obtain ⟨B,hB⟩ := nameValues_mem modM m hw (GenericOver.top_mem gen m) C (by
    intro z hz
    obtain ⟨t,_,h⟩ := hgood ⟨z,modM.transitive C.2 hz⟩ hz
    obtain ⟨y,hy⟩ := (realize_isName modM m (Sum.elim (fun _ : Unit => t) (Sum.elim (fun _ : Unit => ⟨z,modM.transitive C.2 hz⟩) (rowEnv m σ))) (.inr (.inl ())) (.inr (.inr (.inr true))) rfl).1
      ((Language.Formula.realize_inf).1 h).1
    exact ⟨y.1,hy.symm⟩)
  refine ⟨B,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := total x hx
  have hx' : x.1 ∈ a.1.val G := val_nameOfValue A ▸ hx
  obtain ⟨i,_,hi⟩ := (a.1.mem_val_iff_tag G x.1).1 hx'
  have hpair := a.1.pair_mem_code w i
  let c : internalNames M w := ⟨a.1.child i,(coordinates_mem modM.transitive a.2 hpair).1⟩
  let f (b : internalNames M w) := Sum.elim (fun _ : Unit => c) (Sum.elim (fun _ : Unit => b) σ)
  obtain ⟨p,hp,hf⟩ := (m.truth_extension modM hw gen φ _ (f (nameOfValue y)) (by
    rintro (⟨⟩ | (⟨⟩ | j)); exact hi; exact val_nameOfValue y; exact val_nameOfValue (ρ j))).1 hy
  let z : M := ⟨ZFSet.pair (c.1.code w) (w p),modM.pairCode_mem c.2 (m.conditions p)⟩
  have hz : c.1.code w ∈ X := ZFSet.mem_sUnion_of_mem (ZFSet.mem_singleton.2 rfl)
    (ZFSet.mem_sUnion_of_mem (ZFSet.mem_pair.2 (Or.inl rfl) : ({c.1.code w} : ZFSet) ∈
      ZFSet.pair (c.1.code w) (w (a.1.condition i))) hpair)
  have H (b : M) := collect_iff modM m hw φ σ c p z b rfl
  obtain ⟨b,hb,hr⟩ := hC z (ZFSet.pair_mem_prod.2 ⟨hz,ZFSet.mem_range.2 ⟨p,rfl⟩⟩)
    ⟨⟨_,(nameOfValue y).2⟩,(H _).2 ⟨nameOfValue y,rfl,hf⟩⟩
  obtain ⟨η,he,hη⟩ := (H b).1 hr
  let y' : extension M w G := ⟨η.1.val G,η.1,η.2,rfl⟩
  refine ⟨y',hB η.1 (he ▸ hb),?_⟩
  exact (m.truth_extension modM hw gen φ _ (f η) (by
    rintro (⟨⟩ | (⟨⟩ | j)); exact hi; rfl; exact val_nameOfValue (ρ j))).2 ⟨p,hp,hη⟩

private def separationFormula (φ : Fml (Unit ⊕ α)) : Fml (Unit ⊕ (Unit ⊕ RowParams α)) :=
  let z := Sum.inl ()
  let A := Sum.inr (Sum.inl ())
  let param := fun (a : RowParams α) => Sum.inr (Sum.inr a)
  let d := param (Sum.inr true)
  let o := param (Sum.inr false)
  exTag A fun i x t => exBelow (i d) (i o) t fun j q =>
    isPair (j (i z)) (j x) q ⊓ forcingFormula φ
      (Sum.elim (fun _ => j x) (fun a => j (i (param (Sum.inl a))))) Fin.elim0 (j (i d)) (j (i o)) q

private def subname (modM : ZFCMinus M) (a : internalNames M w) (i : a.1.index) : internalNames M w :=
  ⟨a.1.child i,(coordinates_mem modM.transitive a.2 (a.1.pair_mem_code w i)).1⟩

omit [OrderTop P] in
private theorem separation_iff (modM : ZFCMinus M) (m : PosetIn M w) (hw : Function.Injective w)
    (φ : Fml (Unit ⊕ α)) (σ : α → internalNames M w) (a : internalNames M w) (z : M) :
    (separationFormula φ).Realize (Sum.elim (fun _ => z)
      (Sum.elim (fun _ => ⟨a.1.code w,a.2⟩) (rowEnv m σ))) ↔
      ∃ i : a.1.index, ∃ p ≤ a.1.condition i, z.1 = ZFSet.pair ((a.1.child i).code w) (w p) ∧
        Forces (internalNames M w) φ (Sum.elim (fun _ => subname modM a i) σ) Fin.elim0 p := by
  let env := Sum.elim (fun _ : Unit => z) (Sum.elim (fun _ : Unit => ⟨a.1.code w,a.2⟩) (rowEnv m σ))
  rw [separationFormula,realize_exTag modM m env (.inr (.inl ())) a.1 rfl]
  apply exists_congr; intro i
  let t := extend (extend env ⟨(a.1.child i).code w,(subname modM a i).2⟩) ⟨w (a.1.condition i),m.conditions _⟩
  rw [realize_exBelow hw modM m t _ _ _ (a.1.condition i) rfl rfl rfl]
  apply exists_congr; intro p
  apply and_congr_right; intro _
  rw [Language.Formula.realize_inf,realize_isPair modM.transitive]
  apply and_congr_right; intro _
  apply realize_forcingFormula hw modM m φ (extend t ⟨w p,m.conditions p⟩) _ Fin.elim0 _ _ _ rfl rfl
  · rintro (⟨⟩ | k) <;> rfl
  · intro j; exact j.elim0
  · rfl

omit [OrderTop P] in
/-- Separation in the generic extension, with arbitrary parameters from the extension. -/
theorem PosetIn.extension_separation (m : PosetIn M w) (modM : ZFCMinus M) (hw : Function.Injective w)
    (gen : GenericOver M w G) : Separation (extension M w G) := by
  constructor
  intro α φ ρ A
  let a := nameOfValue A
  let σ := nameOfValue ∘ ρ
  let args i := Sum.elim (fun _ : Unit => subname modM a i) σ
  let S := {v : a.1.index × P // v.2 ≤ a.1.condition v.1 ∧ Forces (internalNames M w) φ (args v.1) Fin.elim0 v.2}
  let b := Name.mk S (fun j => a.1.child j.1.1) (fun j => j.1.2)
  let X := ZFSet.sUnion (ZFSet.sUnion (a.1.code w))
  have hX : X ∈ M := modM.union_mem (modM.union_mem a.2)
  have hb (z : ZFSet) : z ∈ b.code w ↔ ∃ i : a.1.index, ∃ p ≤ a.1.condition i,
      z = ZFSet.pair ((a.1.child i).code w) (w p) ∧ Forces (internalNames M w) φ (args i) Fin.elim0 p := by
    change z ∈ ZFSet.range _ ↔ _
    rw [ZFSet.mem_range]
    exact ⟨fun ⟨⟨⟨i,p⟩,hle,hf⟩,he⟩ => ⟨i,p,hle,he.symm,hf⟩,
      fun ⟨i,p,hle,he,hf⟩ => ⟨⟨(i,p),hle,hf⟩,he.symm⟩⟩
  have hsub : b.code w ⊆ ZFSet.prod X (ZFSet.range w) := by
    intro z hz
    obtain ⟨i,p,_,rfl,_⟩ := (hb z).1 hz
    apply ZFSet.pair_mem_prod.2
    refine ⟨?_,ZFSet.mem_range.2 ⟨p,rfl⟩⟩
    exact ZFSet.mem_sUnion_of_mem (ZFSet.mem_singleton.2 rfl)
      (ZFSet.mem_sUnion_of_mem (ZFSet.mem_pair.2 (Or.inl rfl) : ({(a.1.child i).code w} : ZFSet) ∈
        ZFSet.pair ((a.1.child i).code w) (w (a.1.condition i))) (a.1.pair_mem_code w i))
  have hcode := modM.toSeparation.sep_mem modM.transitive (separationFormula φ)
    (Sum.elim (fun _ => ⟨a.1.code w,a.2⟩) (rowEnv m σ)) (modM.prod_mem hX m.carrier)
    (fun z => z ∈ b.code w) (fun z _ => (separation_iff modM m hw φ σ a z).trans (hb z.1).symm)
  have he : (ZFSet.prod X (ZFSet.range w)).sep (fun z => z ∈ b.code w) = b.code w := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_sep]
    exact ⟨And.right,fun h => ⟨hsub h,h⟩⟩
  refine ⟨⟨b.val G,b,he ▸ hcode,rfl⟩,?_⟩
  intro x
  change x.1 ∈ b.val G ↔ _
  rw [b.mem_val_iff_tag,← val_nameOfValue A,a.1.mem_val_iff_tag]
  have truth (i : a.1.index) (hi : (a.1.child i).val G = x.1) :=
    m.truth_extension modM hw gen φ (Sum.elim (fun _ => x) ρ) (args i) (by
      rintro (⟨⟩ | k); exact hi; exact val_nameOfValue (ρ k))
  constructor
  · rintro ⟨⟨⟨i,p⟩,hle,hf⟩,hp,hi⟩
    exact ⟨⟨i,gen.up hle hp,hi⟩,(truth i hi).2 ⟨p,hp,hf⟩⟩
  · rintro ⟨⟨i,ht,hi⟩,hφ⟩
    obtain ⟨p,hp,hf⟩ := (truth i hi).1 hφ
    obtain ⟨q,hq,hqp,hqt⟩ := gen.dir p hp (a.1.condition i) ht
    exact ⟨⟨(i,q),hqt,forces_mono _ φ (args i) Fin.elim0 hqp hf⟩,hq,hi⟩

end
end Forcing.SetFormula
