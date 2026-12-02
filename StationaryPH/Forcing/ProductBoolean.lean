import StationaryPH.Forcing.SectionAtomic
import StationaryPH.Forcing.Boolean

namespace Forcing.PartialProduct
open Set Heyting FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {P Q R : Type u} [Preorder P] [Preorder Q] [Preorder R] (A : PartialProduct M P Q R)

/-- The section of a lower set through G. -/
def sectionLower (D : LowerSet R) : LowerSet Q where
  carrier := {q | ∃ p ∈ A.G, A.π.symm (p,q) ∈ D}
  lower' := by
    rintro q t h ⟨p,hp,ht⟩
    exact ⟨p,hp,D.lower (A.π.symm.monotone (show (p,t) ≤ (p,q) from ⟨le_rfl,h⟩)) ht⟩

/-- The regular open value of the section in the second forcing. -/
def project (D : LowerSet R) : RegularOpen Q := Regular.toRegular (A.sectionLower D)

theorem project_mono {D E : LowerSet R} (h : D ≤ E) : A.project D ≤ A.project E := by
  intro q hq
  apply (mem_regularize _ _).2
  intro t ht
  obtain ⟨r,hr,⟨p,hp,hD⟩⟩ := (mem_regularize _ _).1 hq t ht
  exact ⟨r,hr,p,hp,h hD⟩

theorem project_inf (D E : LowerSet R) : A.project (D ⊓ E) = A.project D ⊓ A.project E := by
  apply le_antisymm (le_inf (A.project_mono inf_le_left) (A.project_mono inf_le_right))
  intro q ⟨hD,hE⟩
  apply (mem_regularize _ _).2
  intro t ht
  obtain ⟨r,hr,p,hp,hrD⟩ := (mem_regularize _ _).1 hD t ht
  obtain ⟨s,hs,p',hp',hsE⟩ := (mem_regularize _ _).1 hE r (hr.trans ht)
  obtain ⟨a,ha,hap,hap'⟩ := A.generic.dir _ hp _ hp'
  exact ⟨s,hs.trans hr,a,ha,D.lower (A.π.symm.monotone (show (a,s) ≤ (p,r) from ⟨hap,hs⟩)) hrD,
    E.lower (A.π.symm.monotone (show (a,s) ≤ (p',s) from ⟨hap',le_rfl⟩)) hsE⟩

private theorem lower_compl_mem {D : LowerSet R} (hd : subsetCode A.r D ∈ M) : subsetCode A.r (Dᶜ : LowerSet R) ∈ M := by
  let env : Fin 3 → M := ![⟨ZFSet.range A.r,A.pR.carrier⟩,⟨orderCode A.r,A.pR.order⟩,⟨_,hd⟩]
  let φ : Fml (Unit ⊕ Fin 3) := allBelow (.inr 0) (.inr 1) (.inl ()) (fun i t => (isMem t (i (.inr 2))).not)
  apply A.pR.subset_mem_of_formula A.model φ env
  intro s
  rw [show φ = _ from rfl,realize_allBelow A.hr A.model A.pR _ _ _ _ s rfl rfl rfl]
  change _ ↔ s ∈ (Dᶜ : LowerSet R)
  rw [mem_lower_compl]
  exact forall_congr' fun t => forall_congr' fun _ => Language.Formula.realize_not.trans
    (not_congr (val_mem_subsetCode A.hr (S := (D : Set R)) (a := t)))

theorem section_le {D : LowerSet R} {s : R} (hg : (A.π s).1 ∈ A.G) (h : s ∈ D) : (A.π s).2 ∈ (A.project D).val := by
  apply (mem_regularize _ _).2
  intro q hq
  exact ⟨q,le_rfl,(A.π s).1,hg,D.lower (A.π.le_iff_le.1 (by rw [A.π.apply_symm_apply]; exact ⟨le_rfl,hq⟩)) h⟩

private theorem section_disjoint (D : LowerSet R) {p q : Q} (h : p ∈ A.sectionLower D) (hq : q ≤ p) :
    q ∉ A.sectionLower Dᶜ := by
  rintro ⟨s,hs,hD⟩
  obtain ⟨t,ht,htD⟩ := h
  obtain ⟨u,_,hus,hut⟩ := A.generic.dir _ hs _ ht
  exact (mem_lower_compl D _).1 hD (A.π.symm (u,q))
    (A.π.symm.monotone (show (u,q) ≤ (s,q) from ⟨hus,le_rfl⟩))
    (D.lower (A.π.symm.monotone (show (u,q) ≤ (t,p) from ⟨hut,hq⟩)) htD)

variable [OrderTop P]

private theorem decide_dense {D : LowerSet R} (hd : subsetCode A.r D ∈ M) (q : Q) :
    ∃ t ≤ q, t ∈ A.sectionLower D ∨ t ∈ A.sectionLower Dᶜ := by
  let E : Set R := (D : Set R) ∪ (Dᶜ : LowerSet R)
  have hE : subsetCode A.r E ∈ M := by
    rw [show E = _ from rfl,subsetCode_union]
    exact union_mem_model A.model.separationReplacement hd (A.lower_compl_mem hd)
  let s := A.π.symm (⊤,q)
  obtain ⟨r,_,hr,hG,hrq⟩ := A.project_dense hE s (by simpa [s] using A.generic.top_mem A.pP) (fun t _ => by
    by_cases h : ∃ u ≤ t, u ∈ D
    · obtain ⟨u,hu,huD⟩ := h; exact ⟨u,hu,Or.inl huD⟩
    · exact ⟨t,le_rfl,Or.inr ((mem_lower_compl D t).2 fun u hu hD => h ⟨u,hu,hD⟩)⟩) q (by simp [s])
  have lift {B : LowerSet R} (hr : r ∈ B) : (A.π r).2 ∈ A.sectionLower B :=
    ⟨(A.π r).1,hG,by simpa using hr⟩
  exact ⟨_,hrq,hr.elim (fun h => Or.inl (lift h)) (fun h => Or.inr (lift h))⟩

theorem project_compl (D : LowerSet R) (hd : subsetCode A.r D ∈ M) : A.project Dᶜ = (A.project D)ᶜ := by
  apply Regular.coe_injective
  apply SetLike.ext
  intro q
  rw [Regular.coe_compl,mem_lower_compl]
  constructor
  · intro h t ht htD
    obtain ⟨r,hr,hrD⟩ := (mem_regularize _ _).1 htD t le_rfl
    obtain ⟨s,hs,hsE⟩ := (mem_regularize _ _).1 h r (hr.trans ht)
    exact A.section_disjoint D hrD hs hsE
  · intro h
    apply (mem_regularize _ _).2
    intro t ht
    obtain ⟨r,hr,hD|hE⟩ := A.decide_dense hd t
    · obtain ⟨p,hp,hpD⟩ := hD
      have H := A.section_le (D := D) (s := A.π.symm (p,r)) (by simpa using hp) hpD
      exact (h r (hr.trans ht) (by simpa using H)).elim
    · exact ⟨r,hr,hE⟩

@[simp] theorem project_top : A.project ⊤ = ⊤ := by
  apply top_unique
  intro q _
  apply (mem_regularize _ _).2
  exact fun t _ => ⟨t,le_rfl,⊤,A.generic.top_mem A.pP,trivial⟩

omit [OrderTop P] in
@[simp] theorem project_bot : A.project ⊥ = ⊥ := by
  apply bot_unique
  intro q hq
  obtain ⟨_,_,_,_,h⟩ := (mem_regularize _ _).1 hq q le_rfl
  exact h

/-- Identification of a transferred regular open value from positive and negative forcing. -/
theorem project_eq {D : LowerSet R} {B : RegularOpen Q} (hd : subsetCode A.r D ∈ M)
    (tr : A.Tracks (· ∈ D) (· ∈ B.val)) : A.project D = B := by
  apply le_antisymm
  · intro q hq
    change q ∈ B.val
    have he : (Regular.toRegular B.val).val = B.val := B.prop.eq
    rw [← he]; apply (mem_regularize B.val q).2
    intro t ht
    obtain ⟨r,hr,p,hp,hD⟩ := (mem_regularize _ _).1 hq t ht
    exact ⟨r,hr,by simpa using tr.pos (A.π.symm (p,r)) (by simpa using hp) hD⟩
  · intro q hB
    apply (mem_regularize _ _).2
    intro t ht
    obtain ⟨r,hr,hD|hE⟩ := A.decide_dense hd t
    · exact ⟨r,hr,hD⟩
    · obtain ⟨p,hp,hE'⟩ := hE
      have h := tr.neg (A.π.symm (p,r)) (by simpa using hp) ((mem_lower_compl D _).1 hE') r (by simp)
      exact (h (B.val.lower (hr.trans ht) hB)).elim

theorem project_memValue {a b : Name R} (ha : a.code A.r ∈ M) (hb : b.code A.r ∈ M) :
    A.project (memValue a b).val = memValue (A.sectionOf a) (A.sectionOf b) := by
  apply A.project_eq _ (A.section_mem a b ha hb)
  let env : Fin 4 → M := ![⟨ZFSet.range A.r,A.pR.carrier⟩,⟨orderCode A.r,A.pR.order⟩,⟨_,ha⟩,⟨_,hb⟩]
  apply A.pR.subset_mem_of_formula A.model (memF (.inr 0) (.inr 1) (.inr 2) (.inr 3) (.inl ())) env
  intro s; exact realize_memF A.hr A.model A.pR _ _ _ _ _ _ rfl rfl a b s rfl rfl rfl

end
end Forcing.PartialProduct
