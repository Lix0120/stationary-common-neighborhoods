import StationaryPH.Iteration.ThreadGeneric
import StationaryPH.Iteration.ModelInclusion
import StationaryPH.Forcing.CheckedForcing

namespace Forcing
open Set FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {P Q : Type u} [Preorder P] [Preorder Q] {w : P → ZFSet.{u}} {v : Q → ZFSet.{u}}

/-- A generic filter on a product is the product of its projections. -/
theorem GenericOver.eq_prod {F : Set (P × Q)} (f : GenericOver M (prodCode w v) F) :
    F = (Prod.fst '' F) ×ˢ (Prod.snd '' F) := by
  ext p; constructor
  · intro h; exact ⟨⟨p,h,rfl⟩,p,h,rfl⟩
  · rintro ⟨⟨a,ha,he⟩,b,hb,hq⟩
    obtain ⟨c,hc,hca,hcb⟩ := f.dir _ ha _ hb
    exact f.up (show c ≤ p from ⟨he ▸ hca.1,hq ▸ hcb.2⟩) hc

theorem decision_set_mem (W : ZFCMinus M) (pos : PosetIn M w) (hw : Function.Injective w)
    (D : Set P) (hD : subsetCode w D ∈ M) : subsetCode w {p | p ∈ D ∨ ∀ q ≤ p, q ∉ D} ∈ M := by
  let args : Fin 3 → M := ![⟨ZFSet.range w,pos.carrier⟩,⟨orderCode w,pos.order⟩,⟨subsetCode w D,hD⟩]
  let f : Fml (Unit ⊕ Fin 3) := isMem (.inl ()) (.inr 2) ⊔ allBelow (.inr 0) (.inr 1) (.inl ())
    (fun i t => (isMem t (i (.inr 2))).not)
  apply pos.subset_mem_of_formula W f args
  intro s
  let ρ : Unit ⊕ Fin 3 → M := Sum.elim (fun _ => ⟨w s,pos.conditions s⟩) args
  change f.Realize ρ ↔ _
  rw [show f = _ from rfl,Language.Formula.realize_sup,realize_isMem,realize_allBelow hw W pos ρ _ _ _ s rfl rfl rfl]
  simp only [Language.Formula.realize_not,realize_isMem]
  exact or_congr (val_mem_subsetCode hw) (forall_congr' fun q => forall_congr' fun _ => not_congr (val_mem_subsetCode hw))

private theorem mem_decisions [OrderTop P] (W : ZFCMinus M) (m : PosetIn M w) (n : PosetIn M v) (hw : Function.Injective w)
    {τ : Name P} (hτ : τ.code w ∈ M) :
    subsetCode (prodCode w v) {p | (check (v p.2)).ForcesMem τ p.1} ∈ M := by
  let args : Fin 4 → M := ![⟨ZFSet.range w,m.carrier⟩,⟨orderCode w,m.order⟩,⟨w ⊤,m.conditions ⊤⟩,⟨_,hτ⟩]
  let φ : Fml (Fin 2 ⊕ Fin 4) := checkForcing (isMem (.inr () : Unit ⊕ Unit) (.inl ())) (.inl 1)
    (.inr 0) (.inr 1) (.inr 2) (.inl 0) (fun _ => .inr 3)
  apply W.relation_mem w v m.carrier n.carrier (fun p q => (check (v q)).ForcesMem τ p) φ args
  intro p q
  exact realize_checkForcing m W hw _ _ _ _ _ _ _ _ (fun _ : Unit => ⟨τ,hτ⟩) p rfl rfl rfl rfl (fun _ => rfl)

variable [OrderTop P] [OrderTop Q]

/-- If F is P × Q-generic over M, its projections are generic over M and M[G], respectively. -/
theorem GenericOver.product_factors (W : ZFCMinus M) (m : PosetIn M w) (n : PosetIn M v)
    (hw : Function.Injective w) (hv : Function.Injective v) {F : Set (P × Q)} (f : GenericOver M (prodCode w v) F) :
    GenericOver M w (Prod.fst '' F) ∧ GenericOver (extension M w (Prod.fst '' F)) v (Prod.snd '' F) := by
  let G := Prod.fst '' F
  let H := Prod.snd '' F
  have ff : GenericOver M (prodCode w v) (G ×ˢ H) := f.eq_prod ▸ f
  have nonempty : (⊤,⊤) ∈ G ×ˢ H := ff.top_mem (posetIn_prod W m n)
  have g : GenericOver M w G := by
    refine ⟨fun p q h hp => (ff.up (show (p,⊤) ≤ (q,⊤) from ⟨h,le_rfl⟩) ⟨hp,nonempty.2⟩).1,?_,?_⟩
    · intro a ha b hb
      obtain ⟨z,hz,hza,hzb⟩ := ff.dir (a,⊤) ⟨ha,nonempty.2⟩ (b,⊤) ⟨hb,nonempty.2⟩
      exact ⟨z.1,hz.1,hza.1,hzb.1⟩
    · intro D hD hd
      have hm : subsetCode (prodCode w v) (D ×ˢ univ) ∈ M := by
        rw [subsetCode_prod,← range_eq_subsetCode]; exact W.prod_mem hD n.carrier
      obtain ⟨z,hz,hz'⟩ := ff.meets _ hm (fun p => by
        obtain ⟨q,hq,hdq⟩ := hd p.1; exact ⟨(q,p.2),⟨hq,le_rfl⟩,hdq,trivial⟩)
      exact ⟨z.1,hz.1,hz'.1⟩
  refine ⟨g,fun p q h hp => (ff.up (show (⊤,p) ≤ (⊤,q) from ⟨le_rfl,h⟩) ⟨nonempty.1,hp⟩).2,?_,?_⟩
  · intro a ha b hb
    obtain ⟨z,hz,hza,hzb⟩ := ff.dir (⊤,a) ⟨nonempty.1,ha⟩ (⊤,b) ⟨nonempty.1,hb⟩
    exact ⟨z.2,hz.2,hza.2,hzb.2⟩
  · rintro D ⟨τ,hτ,eval⟩ dense
    let B := {p : P × Q | (check (v p.2)).ForcesMem τ p.1}
    have hit (q : Q) : q ∈ D ↔ ∃ p ∈ G, (check (v q)).ForcesMem τ p := by
      have e := g.atomic_mem_iff W.separationReplacement.toSetOperations (m.atomicDefinability W hw)
        (W.checkCode_mem w (m.conditions ⊤) (n.conditions q)) hτ
      rwa [val_check (g.top_mem m),eval,val_mem_subsetCode hv] at e
    have z := decision_set_mem W (posetIn_prod W m n) (prodCode_injective hw hv) B (mem_decisions W m n hw hτ)
    obtain ⟨p,hp,hB⟩ := ff.meets _ z (fun a => by
      by_cases h : ∃ x ≤ a, x ∈ B
      · obtain ⟨x,hx,hb⟩ := h; exact ⟨x,hx,Or.inl hb⟩
      · exact ⟨a,le_rfl,Or.inr (fun x hx hb => h ⟨x,hx,hb⟩)⟩)
    rcases hB with yes | no
    · exact ⟨p.2,hp.2,(hit _).2 ⟨p.1,hp.1,yes⟩⟩
    · obtain ⟨q,hq,hD⟩ := dense p.2
      obtain ⟨s,hs,hτq⟩ := (hit q).1 hD
      obtain ⟨a,_,ha,hap⟩ := g.dir _ hs _ hp.1
      exact (no (a,q) ⟨hap,hq⟩ (Name.forcesMem_mono ha hτq)).elim

theorem GenericOver.product_extension (W : ZFCMinus M) (m : PosetIn M w) (n : PosetIn M v)
    (hw : Function.Injective w) (hv : Function.Injective v) {F : Set (P × Q)} (f : GenericOver M (prodCode w v) F) :
    extension M (prodCode w v) F = extension (extension M w (Prod.fst '' F)) v (Prod.snd '' F) := by
  obtain ⟨g,h⟩ := f.product_factors W m n hw hv
  let G := Prod.fst '' F
  let H := Prod.snd '' F
  let U := m.extension_zfc W hw g
  have ground := ground_subset_extension W (m.conditions ⊤) (g.top_mem m)
  let n' := n.of_subset ground
  let T := n'.extension_zfc U hv h
  have gu := ground_subset_extension U (n'.conditions ⊤) (h.top_mem n')
  let pp := posetIn_prod W m n
  let V := pp.extension_zfc W (prodCode_injective hw hv) f
  have mv := ground_subset_extension W (pp.conditions ⊤) (f.top_mem pp)
  have both : subsetCode (prodCode w v) (G ×ˢ H) ∈ extension M (prodCode w v) F := f.eq_prod ▸ f.code_mem_extension W pp
  have gV := DenseIso.fst_mem V G (show H.Nonempty from ⟨⊤,h.top_mem n'⟩) both
  have hV := snd_filter_mem V H (show G.Nonempty from ⟨⊤,g.top_mem m⟩) both
  refine Subset.antisymm (extension_subset_of_generic_mem T (ground.trans gu) (prodCode_injective hw hv) ?_)
    (extension_subset_of_generic_mem V (extension_subset_of_generic_mem V mv hw gV) hv hV)
  rw [congrArg (subsetCode (prodCode w v)) f.eq_prod,subsetCode_prod]; exact T.prod_mem (gu (g.code_mem_extension W m)) (h.code_mem_extension U n')

end
end Forcing
