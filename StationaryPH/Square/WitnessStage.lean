import StationaryPH.Square.JensenRegular
import StationaryPH.Square.JensenSystem


namespace Square.Jensen
open Set FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
open Constructible (ordinal)
universe u
noncomputable section

theorem level_mem_level_iff {β α : Ordinal.{u}} : level β ∈ level α ↔ β < α :=
  ⟨fun h => lt_of_not_ge fun he => ZFSet.mem_irrefl _ (level_mono he h),level_mem_level⟩

/-- α is regular in J_(β+1). -/
def regularAt (Y k : ZFSet.{u}) : Prop := ∀ g ∈ rud Y, ∀ d ∈ k,
    ∃ b ∈ k, ∀ i ∈ d, valueAt g i ∈ k → valueAt g i ∈ b

theorem regularAt_iff {α : Ordinal.{u}} (k : (level α).toSet) : regularAt (level α) k.1 ↔
    regularOrdinalF.Realize (fun _ => (⟨k.1,level_mono (Order.le_succ α) k.2⟩ : (level (Order.succ α)).toSet)) := by
  rw [realize_regularOrdinalF (transitive_level _)]
  simp only [Subtype.forall,ZFSet.mem_toSet,level_succ,regularAt]
  exact ⟨fun h d hd g hg => h g hg d hd,fun h g hg d hd => h d hd g hg⟩

private def regularAtF {ι : Type} (Y k : ι) : Fml ι := allSets fun l g =>
  (memRudF.{u} g (l Y)).imp ((bounded_regularValues.{u} g (l k)).choose.formula id)

private theorem realize_regularAtF {W : Set ZFSet.{u}} (hw : Transitive W) (hc : Closed W) {ι : Type}
    (ρ : ι → W) (Y k : ι) : (regularAtF.{u} Y k).Realize ρ ↔ regularAt (ρ Y).1 (ρ k).1 := by
  simp only [regularAtF,realize_allSets,Language.Formula.realize_imp,realize_memRudF hw hc,
    Delta.absolute hw,extend,Sum.elim_inl,Sum.elim_inr]
  have e (g : W) := (bounded_regularValues.{u} (Sum.inr () : ι ⊕ Unit) (Sum.inl k)).choose_spec
    (fun t => ((extend ρ g) t).1)
  have mem (g : ZFSet) (hg : g ∈ rud (ρ Y).1) : g ∈ W := closure_least hc (a := Insert.insert (ρ Y).1 (ρ Y).1)
    (fun _ h => (ZFSet.mem_insert_iff.1 h).elim (fun e => e ▸ (ρ Y).2) (hw (ρ Y).2)) hg
  exact ⟨fun h g hg => (e ⟨g,mem g hg⟩).1 (h _ hg),fun h g hg => (e g).2 (h g.1 hg)⟩

private def testF {ι : Type} (φ : predicateLanguage.Sentence) (Y b k d : ι) : Fml ι :=
  isSubset d k ⊓ ((Relativize.sentence.{u} φ).formula ![Y,b,d]).not

private theorem realize_testF {W : Set ZFSet.{u}} (hw : Transitive W) {ι : Type} (ρ : ι → W)
    (φ : predicateLanguage.Sentence) (Y b k d : ι) :
    (testF.{u} φ Y b k d).Realize ρ ↔ (ρ d).1 ⊆ (ρ k).1 ∧ ¬ (Point (ρ Y).1 (ρ b).1 (ρ d).1 ⊨ φ) := by
  simp only [testF,Language.Formula.realize_inf,Language.Formula.realize_not,realize_isSubset hw,Delta.absolute hw]
  have he : (fun i : Fin 3 => (ρ (![Y,b,d] i)).1) = ![(ρ Y).1,(ρ b).1,(ρ d).1] := by funext i; fin_cases i <;> rfl
  rw [he,Relativize.eval_sentence]

/-- The three conditions defining Q' in Jensen, §6. The parameter b is B ∩ α. -/
def Witness (φ : predicateLanguage.Sentence) (b : ZFSet.{u}) (α β : Ordinal.{u}) : Prop :=
  α < β ∧ b ∈ level β ∧ regularAt (level β) (ordinal α) ∧
    ∃ d ∈ level β, d ⊆ ordinal α ∧ ¬ (Point (level α) b d ⊨ φ)

private def localF {ι : Type} (φ : predicateLanguage.Sentence) (k b : ι) : Fml ι :=
  exSets fun l Y => levelF.{u} (l k) Y ⊓ (exSets fun m d => testF.{u} φ (m Y) (m (l b)) (m (l k)) d)

private theorem realize_localF {β : Ordinal.{u}} {ι : Type} (ρ : ι → (level β).toSet)
    (φ : predicateLanguage.Sentence) (k b : ι) {α : Ordinal.{u}} (hk : (ρ k).1 = ordinal α) :
    (localF.{u} φ k b).Realize ρ ↔ α < β ∧
      ∃ d ∈ level β, d ⊆ ordinal α ∧ ¬ (Point (level α) (ρ b).1 d ⊨ φ) := by
  simp only [localF,realize_exSets,Language.Formula.realize_inf,realize_testF (transitive_level _),
    extend,Sum.elim_inl,Sum.elim_inr,hk]
  constructor
  · rintro ⟨Y,hY,d,hy,hd⟩
    have e : Y.1 = level α := eq_level_of_realize (transitive_level _) (level_closed _) _ (by exact hk) hY
    exact ⟨level_mem_level_iff.1 (e ▸ Y.2),d.1,d.2,hy,e ▸ hd⟩
  · rintro ⟨hlt,d,hd,hy,h⟩
    exact ⟨⟨_,level_mem_level hlt⟩,realize_levelF_of_graph (transitive_level β) (level_closed β) _ hk
      (level_mono (Order.succ_le_iff.2 hlt) (levelGraph_mem α)) rfl,⟨d,hd⟩,hy,h⟩

theorem witness_map_iff {δ β γ α : Ordinal.{u}}
    (j : (level δ).toSet ↪ₑ[setLanguage] (level β).toSet) (k b : (level δ).toSet)
    (hk : k.1 = ordinal γ) (hj : (j k).1 = ordinal α) (φ : predicateLanguage.Sentence) :
    Witness φ (j b).1 α β ↔ Witness φ b.1 γ δ := by
  let p : Fin 2 → (level δ).toSet := ![k,b]
  have h := j.map_formula (localF.{u} φ (0 : Fin 2) 1) p
  rw [realize_localF (j ∘ p) φ 0 1 hj,realize_localF p φ 0 1 hk] at h
  have r := ((regularAt_iff (j k)).trans (regular_in_succ_iff j k)).trans (regularAt_iff k).symm
  rw [hk,hj] at r
  change (α < β ∧ ∃ d ∈ level β, d ⊆ ordinal α ∧ _) ↔ (γ < δ ∧ ∃ d ∈ level δ, d ⊆ ordinal γ ∧ _) at h
  exact ⟨fun ⟨h₁,_,h₂,h₃⟩ => ⟨(h.1 ⟨h₁,h₃⟩).1,b.2,r.1 h₂,(h.1 ⟨h₁,h₃⟩).2⟩,
    fun ⟨h₁,_,h₂,h₃⟩ => ⟨(h.2 ⟨h₁,h₃⟩).1,(j b).2,r.2 h₂,(h.2 ⟨h₁,h₃⟩).2⟩⟩

private def beforeF {ι : Type} (φ : predicateLanguage.Sentence) (k b : ι) : Fml ι :=
  exSets fun l η => exSets fun m Y =>
    ordinalF (m η) ⊓ (levelF.{u} (m η) Y ⊓ (isMem (m (l b)) Y ⊓ (regularAtF.{u} Y (m (l k)) ⊓
      exIn Y fun n X => levelF.{u} (n (m (l k))) X ⊓
        (exIn (n Y) fun s d => testF.{u} φ (s X) (s (n (m (l b)))) (s (n (m (l k)))) d))))

private theorem realize_beforeF {β : Ordinal.{u}} {ι : Type} (ρ : ι → (level β).toSet)
    (φ : predicateLanguage.Sentence) (k b : ι) {α : Ordinal.{u}} (hk : (ρ k).1 = ordinal α) :
    (beforeF.{u} φ k b).Realize ρ ↔ ∃ η < β, Witness φ (ρ b).1 α η := by
  have tr : Transitive (level β).toSet := transitive_level β
  simp only [beforeF,realize_exSets,realize_exIn tr,Language.Formula.realize_inf,realize_ordinalF tr,
    realize_isMem,realize_regularAtF tr (level_closed _),realize_testF tr,extend,Sum.elim_inl,Sum.elim_inr,hk,exists_prop]
  constructor
  · rintro ⟨η,Y,ho,hY,hb,hreg,X,hX,lX,d,hd,hsub,hfail⟩
    have ord := (Constructible.ordinal_rank_eq ho).symm
    have eY : Y.1 = level η.1.rank := eq_level_of_realize tr (level_closed _) _ (by exact ord) hY
    have eX : X = level α := eq_level_of_realize tr (level_closed _) _ (by exact hk) lX
    exact ⟨η.1.rank,level_mem_level_iff.1 (eY ▸ Y.2),level_mem_level_iff.1 (eX ▸ eY ▸ hX),
      eY ▸ hb,eY ▸ hreg,d,eY ▸ hd,hsub,eX ▸ hfail⟩
  · rintro ⟨η,hη,hα,hb,reg,d,hd,sub,fail⟩
    let i : (level β).toSet := ⟨ordinal η,ordinal_mem_of_lt hη⟩
    let Y : (level β).toSet := ⟨level η,level_mem_level hη⟩
    refine ⟨i,Y,Constructible.ordinal_isOrdinal _,realize_levelF_of_graph tr (level_closed _) _ rfl
      (level_mono (Order.succ_le_iff.2 hη) (levelGraph_mem η)) rfl,hb,reg,level α,level_mem_level hα,?_⟩
    exact ⟨realize_levelF_of_graph tr (level_closed _) _ hk
      (level_mono (Order.succ_le_iff.2 (hα.trans hη)) (levelGraph_mem α)) rfl,d,hd,sub,fail⟩

/-- Least witnesses for Q' are preserved and reflected by elementary maps of
the J-levels containing the two parameters. -/
theorem least_witness_map_iff {δ β γ α : Ordinal.{u}}
    (j : (level δ).toSet ↪ₑ[setLanguage] (level β).toSet) (k b : (level δ).toSet)
    (hk : k.1 = ordinal γ) (hj : (j k).1 = ordinal α) (φ : predicateLanguage.Sentence) :
    (Witness φ (j b).1 α β ∧ ¬ ∃ η < β, Witness φ (j b).1 α η) ↔
      Witness φ b.1 γ δ ∧ ¬ ∃ η < δ, Witness φ b.1 γ η := by
  let p : Fin 2 → (level δ).toSet := ![k,b]
  have h := j.map_formula (beforeF.{u} φ (0 : Fin 2) 1) p
  rw [realize_beforeF (j ∘ p) φ 0 1 hj,realize_beforeF p φ 0 1 hk] at h
  exact and_congr (witness_map_iff j k b hk hj φ) (not_congr h)

end
end Square.Jensen
