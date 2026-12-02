import StationaryPH.Levy.SmallPreservation

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {P I : Type u} [Preorder P] [OrderTop P] {w : P → ZFSet.{u}} {G : Set P}

private abbrev rows (f : I → Name P) (w : P → ZFSet.{u}) :=
  ZFSet.prod (ZFSet.range (fun i => (f i).code w)) (ZFSet.range w)

private def rowName (f : I → Name P) (w : P → ZFSet.{u}) (t : ZFSet.{u}) : Name P :=
  .mk {s : I × P // ZFSet.pair ((f s.1).code w) (w s.2) ∈ t} (fun s => f s.1.1) (fun s => s.1.2)

omit [Preorder P] [OrderTop P] in
private theorem code_rowName (f : I → Name P) (w : P → ZFSet.{u}) {t : ZFSet.{u}} (ht : t ⊆ rows f w) :
    (rowName f w t).code w = t := by
  apply ZFSet.ext; intro z
  change z ∈ ZFSet.range _ ↔ _
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨i,q⟩,h⟩,rfl⟩; exact h
  · intro h
    obtain ⟨a,ha,b,hb,rfl⟩ := ZFSet.mem_prod.1 (ht h)
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 ha
    obtain ⟨q,rfl⟩ := ZFSet.mem_range.1 hb
    exact ⟨⟨(i,q),h⟩,rfl⟩

omit [OrderTop P] in
private theorem restrict_rows (m : ZFCMinus V) (p : PosetIn V w) (hw : Function.Injective w)
    (f : I → Name P) (hD : ZFSet.range (fun i => (f i).code w) ∈ V)
    (τ : Name P) (hτ : τ.code w ∈ V) : ∃ t ∈ powerIn V (rows f w),
    ∀ i q, ZFSet.pair ((f i).code w) (w q) ∈ t ↔ (f i).ForcesMem τ q := by
  let φ : Fml (Unit ⊕ Fin 3) := exSets fun a x => exSets fun b q =>
    isPair (b (a (.inl ()))) (b x) q ⊓ memF (b (a (.inr 0))) (b (a (.inr 1))) (b x) (b (a (.inr 2))) q
  let ρ : Fin 3 → V := ![⟨ZFSet.range w,p.carrier⟩,⟨orderCode w,p.order⟩,⟨τ.code w,hτ⟩]
  let R := rows f w
  let s (z : ZFSet.{u}) := ∃ i q, z = ZFSet.pair ((f i).code w) (w q) ∧ (f i).ForcesMem τ q
  have eval (z : V) (a q : V) (i : I) (r : P) (ha : a.1 = (f i).code w) (hq : q.1 = w r) :
      (memF (.inl (.inl (.inr (0 : Fin 3)))) (.inl (.inl (.inr 1))) (.inl (.inr ()))
        (.inl (.inl (.inr 2))) (.inr ())).Realize (extend (extend (Sum.elim (fun _ : Unit => z) ρ) a) q) ↔
        (f i).ForcesMem τ r :=
    realize_memF hw m p _ _ _ _ _ _ rfl rfl _ _ _ ha rfl hq
  have hs : R.sep s ∈ V := m.sep_mem m.transitive φ ρ (m.prod_mem hD p.carrier) s (by
    intro z hz
    obtain ⟨a,ha,q,hq,he⟩ := ZFSet.mem_prod.1 hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 ha
    obtain ⟨r,rfl⟩ := ZFSet.mem_range.1 hq
    simp only [φ,realize_exSets,FirstOrder.Language.Formula.realize_inf,realize_isPair m.transitive]
    constructor
    · rintro ⟨a,q,h,hf⟩
      obtain ⟨ea,eq⟩ := ZFSet.pair_inj.1 (h.symm.trans he)
      exact ⟨i,r,he,(eval z a q i r ea eq).1 hf⟩
    · rintro ⟨j,t,he',hf⟩
      have hj := m.transitive hD (ZFSet.mem_range.2 ⟨j,rfl⟩)
      exact ⟨⟨_,hj⟩,⟨_,p.conditions t⟩,he',(eval z _ _ j t rfl rfl).2 hf⟩)
  refine ⟨R.sep s,mem_powerIn.2 ⟨fun _ h => (ZFSet.mem_sep.1 h).1,hs⟩,?_⟩
  intro i q; rw [ZFSet.mem_sep]
  have H (j : I) (r : P) (hc : (f i).code w = (f j).code w) (eq : w q = w r) :
      (f j).ForcesMem τ r ↔ (f i).ForcesMem τ q := by
    let z : V := ⟨(f i).code w,m.transitive hD (ZFSet.mem_range.2 ⟨i,rfl⟩)⟩
    let a : V := ⟨w q,p.conditions q⟩
    exact (eval z z a j r hc eq).symm.trans (eval z z a i q rfl rfl)
  refine ⟨fun ⟨_,j,r,e,h⟩ => (H j r (ZFSet.pair_inj.1 e).1 (ZFSet.pair_inj.1 e).2).1 h,fun h =>
    ⟨ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_range.2 ⟨i,rfl⟩,ZFSet.mem_range.2 ⟨q,rfl⟩⟩,i,q,rfl,h⟩⟩

/-- Set forcing preserves the Power Set axiom over a transitive model of ZFC. -/
theorem extension_powerSet (m : ZFCMinus V) (powers : HasPowerSet V) (p : PosetIn V w)
    (hw : Function.Injective w) (gen : GenericOver V w G) : HasPowerSet (extension V w G) := by
  let W := extension V w G
  have wm := p.extension_zfc m hw gen
  intro A hA
  obtain ⟨a,ha,rfl⟩ := hA
  cases a with | mk I f r =>
  let a := Name.mk I f r
  let D := ZFSet.range (fun i => (f i).code w)
  let z (i : I) := ZFSet.pair ((f i).code w) (w (r i))
  have hD : D ∈ V := by
    have h := m.termImage_mem (v := z) (show ZFSet.range z ∈ V from ha) (Term.first Term.input)
    simpa only [z,firstCoord_pair] using h
  let C := powerIn V (rows f w)
  have hC : C ∈ V := powers _ (m.prod_mem hD p.carrier)
  obtain ⟨B,cover⟩ := nameValues_mem m p hw (SetFormula.GenericOver.top_mem gen p) ⟨C,hC⟩
    (fun t ht => ⟨_,code_rowName f w (mem_powerIn.1 ht).1⟩)
  have contain (x : ZFSet.{u}) (hx : x ∈ powerIn W (a.val G)) : x ∈ B.1 := by
    obtain ⟨hsub,τ,hτ,rfl⟩ := mem_powerIn.1 hx
    obtain ⟨t,ht,htag⟩ := restrict_rows m p hw f hD τ hτ
    let σ := rowName f w t
    have he : σ.val G = τ.val G := by
      apply ZFSet.ext; intro x
      rw [σ.mem_val_iff_tag]
      have truth (i : I) := gen.atomic_mem_iff m.separationReplacement.toSetOperations (p.atomicDefinability m hw)
        (m.transitive hD (ZFSet.mem_range.2 ⟨i,rfl⟩)) hτ
      constructor
      · rintro ⟨⟨⟨i,q⟩,h⟩,hq,rfl⟩
        exact (truth i).2 ⟨q,hq,(htag i q).1 h⟩
      · intro hx
        obtain ⟨i,_,rfl⟩ := (a.mem_val_iff_tag G x).1 (hsub hx)
        obtain ⟨q,hq,hf⟩ := (truth i).1 hx
        exact ⟨⟨(i,q),(htag i q).2 hf⟩,hq,rfl⟩
    exact he ▸ cover σ (by rw [show σ.code w = t from code_rowName f w (mem_powerIn.1 ht).1]; exact ht)
  let U : W := ⟨a.val G,a,ha,rfl⟩
  have sep := wm.sep_mem wm.transitive (isSubset (Sum.inl ()) (Sum.inr ())) (fun _ => U) B.2
    (fun s => s ⊆ U.1) (fun _ _ => realize_isSubset wm.transitive _ _ _)
  have he : B.1.sep (fun s => s ⊆ U.1) = powerIn W U.1 := by
    apply ZFSet.ext; intro x; rw [ZFSet.mem_sep,mem_powerIn]
    exact ⟨fun ⟨hb,hs⟩ => ⟨hs,wm.transitive B.2 hb⟩,fun h => ⟨contain x (mem_powerIn.2 h),h.1⟩⟩
  exact he ▸ sep

end
end Levy
