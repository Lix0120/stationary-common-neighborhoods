import StationaryPH.Iteration.FilterName
import StationaryPH.Iteration.ProductFactors

namespace Forcing.GenericFilterName
open Set FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {P Q S : Type u} [Preorder P] [Preorder Q] [Preorder S] {M N : Set ZFSet.{u}}
variable {w : P → ZFSet.{u}} {v : Q → ZFSet.{u}}

/-- The name for the D-generic obtained from the canonical generic on a presentation of D/G. -/
def ofQuotient (W : ZFCMinus M) (m : PosetIn M w) (n : PosetIn M v) (hw : Function.Injective w) (hv : Function.Injective v)
    (π : Q → P) (mono : Monotone π) (hπ : graph v (w ∘ π) ∈ M) (lift : ∀ q p, p ≤ π q → ∃ t ≤ q, π t ≤ p)
    {G : Set P} (g : GenericOver M w G) (i : S ≃o {q // π q ∈ G}) : GenericFilterName M v S where
  mem s q := (i s).1 ≤ q
  mono h hl := (show (i _).1 ≤ (i _).1 from i.monotone h).trans hl
  up h hl := hl.trans h
  directed h k := ⟨_,le_rfl,_,h,k,le_rfl⟩
  meets D hd dense s := by
    obtain ⟨q,hl,hq,hg⟩ := Projection.quotient_dense W m n hw hv π mono hπ lift g D hd dense (i s).1 (i s).2
    exact ⟨i.symm ⟨q,hg⟩,i.le_iff_le.1 (by simpa using (show (⟨q,hg⟩ : {q // π q ∈ G}) ≤ i s from hl)),q,hq,by simp⟩

def restrict (g : GenericFilterName N w S) (h : M ⊆ N) : GenericFilterName M w S :=
  ⟨g.mem,g.mono,g.up,g.directed,fun D hd => g.meets D (h hd)⟩

theorem meets_below (g : GenericFilterName M w S) (W : ZFCMinus M) (m : PosetIn M w)
    (hw : Function.Injective w) (D : Set P) (hd : subsetCode w D ∈ M) {p : P} {s : S} (hp : g.mem s p)
    (dense : ∀ q ≤ p, ∃ t ≤ q, t ∈ D) : ∃ t ≤ s, ∃ r ∈ D, g.mem t r := by
  obtain ⟨t,ht,q,hq,hg⟩ := g.meets _ (decision_set_mem W m hw D hd) (fun q => by
    by_cases h : ∃ r ≤ q, r ∈ D
    · obtain ⟨r,hr,hm⟩ := h; exact ⟨r,hr,Or.inl hm⟩
    · exact ⟨q,le_rfl,Or.inr (fun z hz hD => h ⟨z,hz,hD⟩)⟩) s
  rcases hq with yes | no
  · exact ⟨t,ht,q,yes,hg⟩
  · obtain ⟨u,_,r,hr,hp',_⟩ := g.directed hg (g.mono ht hp)
    obtain ⟨z,hz,hdz⟩ := dense _ hp'; exact (no z (hz.trans hr) hdz).elim

/-- The name for the image of a generic filter under an isomorphism of dense suborders. -/
def denseImage (g : GenericFilterName M w S) (W : ZFCMinus M) (m : PosetIn M w) (n : PosetIn M v)
    (hw : Function.Injective w) (hv : Function.Injective v) {A : Set P} {B : Set Q} (e : A ≃o B)
    (he : DenseIso.code w v e ∈ M) (da : ∀ p, ∃ q ∈ A, q ≤ p) (db : ∀ p, ∃ q ∈ B, q ≤ p) : GenericFilterName M v S where
  mem s q := ∃ a : A, g.mem s a.1 ∧ (e a).1 ≤ q
  mono hs h := by obtain ⟨a,ha,he⟩ := h; exact ⟨a,g.mono hs ha,he⟩
  up h H := by obtain ⟨a,ha,he⟩ := H; exact ⟨a,ha,he.trans h⟩
  directed := by
    rintro s p q ⟨a,ha,hp⟩ ⟨b,hb,hq⟩
    obtain ⟨t,ht,r,hr,hl,hm⟩ := g.directed ha hb
    obtain ⟨u,hu,z,⟨hz,hzr⟩,hg⟩ := g.meets_below W m hw _ (DenseIso.below_mem W m hw (DenseIso.domain_mem W e he) r) hm
      (fun y hy => by obtain ⟨z,hz,hzy⟩ := da y; exact ⟨z,hzy,hz,hzy.trans hy⟩)
    let c : A := ⟨z,hz⟩
    exact ⟨u,hu.trans ht,(e c).1,(show (e c).1 ≤ (e a).1 from e.monotone (hzr.trans hr)).trans hp,
      (show (e c).1 ≤ (e b).1 from e.monotone (hzr.trans hl)).trans hq,c,hg,le_rfl⟩
  meets D hd dD s := by
    obtain ⟨t,ht,p,⟨i,hi,q,hq,hl⟩,hm⟩ := g.meets _ (DenseIso.pre_mem W m n hw hv e he D hd) (fun p => by
      obtain ⟨a,ha,hap⟩ := da p
      obtain ⟨q,hq,hqd⟩ := dD (e ⟨a,ha⟩).1
      obtain ⟨b,hb,hbq⟩ := db q
      let k := e.symm ⟨b,hb⟩
      have eq : (e k).1 = b := congrArg Subtype.val (e.apply_symm_apply _)
      have ka : k ≤ (⟨a,ha⟩ : A) := e.le_iff_le.1 (show (e k).1 ≤ _ from eq ▸ hbq.trans hq)
      exact ⟨k.1,(show k.1 ≤ a from ka).trans hap,k,rfl,q,hqd,eq ▸ hbq⟩) s
    exact ⟨t,ht,q,hq,i,hi.symm ▸ hm,hl⟩

/-- Change of presentation by a ground order isomorphism. -/
def pullIso (g : GenericFilterName M v S) (W : ZFCMinus M) (hw : Function.Injective w) (e : P ≃o Q)
    (he : graph w (v ∘ e) ∈ M) : GenericFilterName M w S where
  mem s p := g.mem s (e p)
  mono := g.mono
  up h hp := g.up (e.monotone h) hp
  directed := by
    intro s p q hp hq
    obtain ⟨t,ht,r,hr,hl,hm⟩ := g.directed hp hq
    exact ⟨t,ht,e.symm r,by simpa using e.symm.monotone hr,by simpa using e.symm.monotone hl,by simpa⟩
  meets D hd dD s := by
    let a (p : D) := w p.1
    have h := W.termImage_mem (show ZFSet.range a ∈ M from hd) (.app (.param he) .input)
    have eq : ZFSet.range (fun p : D => valueAt (graph w (v ∘ e)) (a p)) = subsetCode v (e '' D) := by
      apply ZFSet.ext; intro z; rw [ZFSet.mem_range,mem_subsetCode]
      simp only [a,valueAt_graph hw,Function.comp_apply]
      exact ⟨fun ⟨p,hp⟩ => ⟨_,⟨p.1,p.2,rfl⟩,hp⟩,fun ⟨_,⟨p,hp,rfl⟩,hz⟩ => ⟨⟨p,hp⟩,hz⟩⟩
    obtain ⟨t,ht,_,⟨p,hp,rfl⟩,hg⟩ := g.meets _ (eq ▸ h) (fun r => by
      obtain ⟨z,hz,hdz⟩ := dD (e.symm r); exact ⟨e z,by simpa using e.monotone hz,⟨z,hdz,rfl⟩⟩) s
    exact ⟨t,ht,p,hp,hg⟩

end
end Forcing.GenericFilterName
