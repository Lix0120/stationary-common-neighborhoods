import StationaryPH.Iteration.FilterName

namespace Forcing.GenericFilterName
open Set FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {P S : Type u} [Preorder P] [Preorder S] {M : Set ZFSet.{u}} {w : P → ZFSet.{u}}
variable (g : GenericFilterName M w S) {α : Type}

def names := Set.range fun a : internalNames M w => g.eval a.1
def name (a : internalNames M w) : g.names := ⟨g.eval a.1,a,rfl⟩

theorem forces_iff (W : ZFCMinus M) (m : PosetIn M w) (hw : Function.Injective w) {n : ℕ}
    (φ : setLanguage.BoundedFormula α n) (a : α → internalNames M w) (xs : Fin n → internalNames M w) (s : S) :
    Forces g.names φ (g.name ∘ a) (g.name ∘ xs) s ↔ g.locally (Forces (internalNames M w) φ a xs) s := by
  have term (z : setLanguage.Term (α ⊕ Fin n)) : nameOf (g.name ∘ a) (g.name ∘ xs) z = g.eval (nameOf a xs z) := by
    unfold nameOf; rcases varOf z with x|x <;> rfl
  have mem (z : setLanguage.Term (α ⊕ Fin n)) : (nameOf a xs z).code w ∈ M := (Sum.elim a xs (varOf z)).2
  induction φ generalizing s with
  | falsum =>
    exact ⟨False.elim,fun h => by obtain ⟨_,_,_,_,no⟩ := h s le_rfl; exact no⟩
  | equal x y =>
    simp only [Forces,term]; exact g.eq_iff (m.atomicDefinability W hw) W.transitive (mem x) (mem y) s
  | rel R x =>
    cases R; simp only [Forces,term]
    exact g.mem_iff (m.atomicDefinability W hw) W.transitive (mem _) (mem _) s
  | imp φ ψ left right =>
    constructor
    · intro H t ht
      obtain ⟨u,hu,p,hp,hg⟩ := g.meets _ (m.impDeciders_mem hw W φ ψ a xs) (impDeciders_dense φ ψ a xs) t
      rcases hp with yes | ⟨hp',no⟩
      · exact ⟨u,hu,p,hg,yes⟩
      · have hf := (left xs u term mem).2 (g.locally_of hg hp')
        obtain ⟨z,hz,r,hr,hh⟩ := (right xs u term mem).1 (H u (hu.trans ht) hf) u le_rfl
        obtain ⟨_,_,k,hk,hl,_⟩ := g.directed (g.mono hz hg) hr
        exact (no k hk (forces_mono _ ψ _ _ hl hh)).elim
    · intro H t ht hφ
      apply (right xs t term mem).2
      intro z hz
      obtain ⟨u,hu,p,hp,himp⟩ := H z (hz.trans ht)
      obtain ⟨v,hv,r,hr,hφ'⟩ := (left xs t term mem).1 hφ u (hu.trans hz)
      obtain ⟨y,hy,k,hk,hl,hm⟩ := g.directed (g.mono hv hp) hr
      exact ⟨y,hy.trans (hv.trans hu),k,hm,himp k hk (forces_mono _ φ _ _ hl hφ')⟩
  | @all n φ ih =>
    have go (x : internalNames M w) (t : S) :
        Forces g.names φ (g.name ∘ a) (Fin.snoc (g.name ∘ xs) (g.name x)) t ↔
        g.locally (Forces (internalNames M w) φ a (Fin.snoc xs x)) t := by
      have he : g.name ∘ Fin.snoc xs x = Fin.snoc (g.name ∘ xs) (g.name x) :=
        funext (fun i => Fin.lastCases (by simp) (fun k => by simp) i)
      rw [← he]
      apply ih
      · intro z; unfold nameOf; rcases varOf z with j|j <;> rfl
      · exact fun z => (Sum.elim a (Fin.snoc xs x) (varOf z)).2
    constructor
    · intro H t ht
      obtain ⟨u,hu,p,hp,hg⟩ := g.meets _ (m.allDeciders_mem hw W φ a xs) (allDeciders_dense φ a xs) t
      rcases hp with yes | ⟨x,no⟩
      · exact ⟨u,hu,p,hg,yes⟩
      · obtain ⟨v,hv,r,hr,hh⟩ := (go x s).1 (H (g.name x)) u (hu.trans ht)
        obtain ⟨_,_,k,hk,hl,_⟩ := g.directed (g.mono hv hg) hr
        exact (no k hk (forces_mono _ φ _ _ hl hh)).elim
    · intro H x
      obtain ⟨y,hy⟩ := x.2
      obtain rfl : g.name y = x := Subtype.ext hy
      apply (go y s).2
      intro t ht
      obtain ⟨u,hu,p,hp,h⟩ := H t ht
      exact ⟨u,hu,p,hp,h y⟩

end
end Forcing.GenericFilterName
