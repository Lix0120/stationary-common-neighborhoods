import StationaryPH.Square.PairCompression

namespace Square.Jensen.OrdinalPairs
open Set Function Extraction.InternalSets Forcing.SetFormula.OrdinalPairing
open Constructible (ordinal ordinal_rank_eq rank_ordinal mem_ordinal)
open private square mem_square boundedBefore beforeCode before_code from StationaryPH.Square.PairHistory
open scoped Ordinal
universe u
noncomputable section

private def predTerm : Term (Fin 2) :=
  (square (.var 0)).separate (boundedBefore.{u}.choose.map ![none,some 1])

private theorem mem_predTerm (ν : Ordinal.{u}) (q : Pair.{u}) (z : ZFSet.{u}) :
    z ∈ predTerm.{u}.eval ![ordinal ν,code q] ↔ ∃ p : Pair.{u}, max p.1 p.2 < ν ∧ Before p q ∧ code p = z := by
  rw [predTerm,Term.mem_separate,mem_square,Delta.eval_map]
  have bp := boundedBefore.{u}.choose_spec (env ![ordinal ν,code q] z ∘ ![none,some 1])
  change _ ↔ beforeCode z (code q) at bp
  rw [bp]
  constructor
  · rintro ⟨⟨a,ha,b,hb,rfl⟩,h⟩
    obtain ⟨i,hi,rfl⟩ := mem_ordinal.1 ha
    obtain ⟨j,hj,rfl⟩ := mem_ordinal.1 hb
    exact ⟨(i,j),max_lt hi hj,(before_code (i,j) q).1 h,rfl⟩
  · rintro ⟨p,lt,be,rfl⟩
    exact ⟨⟨_,mem_ordinal.2 ⟨p.1,(le_max_left _ _).trans_lt lt,rfl⟩,_,mem_ordinal.2 ⟨p.2,(le_max_right _ _).trans_lt lt,rfl⟩,rfl⟩,
      (before_code _ _).2 be⟩

set_option maxHeartbeats 850000 in
/-- The compression in the limit case of Jensen's Lemma 2.10.1. -/
def limitCompression {α γ : Ordinal.{u}} (lt : γ < α) (E : Enumeration γ)
    (small : max (point (ω*α)).1 (point (ω*α)).2 < ω*γ) : Compression α γ := by
  let θ := ω*α
  let ν := ω*γ
  let q := point θ
  have θlt : ν < θ := Ordinal.mul_lt_mul_of_pos_left lt Ordinal.omega0_pos
  have bound' (i : Index α) : max (point i.1).1 (point i.1).2 < ν := by
    rcases (before_iff _ _).1 (before_points.2 i.2) with h|⟨e,_⟩
    exacts [h.trans small,e ▸ small]
  let f (i : Index α) : Index γ × Index γ := (⟨(point i.1).1,(le_max_left _ _).trans_lt (bound' i)⟩,⟨(point i.1).2,(le_max_right _ _).trans_lt (bound' i)⟩)
  have fi : Injective f := by
    intro i j e
    apply Subtype.ext; apply injective
    exact Prod.ext (congrArg (fun p : Index γ × Index γ => p.1.1) e) (congrArg (fun p : Index γ × Index γ => p.2.1) e)
  choose g gi hg using E.inverse_mem
  let G := graph (coords (α := γ)) (fun p => ord (g p))
  have Gmem : G ∈ level α := level_mono (Order.succ_le_iff.2 lt) hg
  have val (p : Index γ × Index γ) : valueAt G (coords p) = ord (g p) := valueAt_graph (coords_inj γ) p
  let V := Option (Fin 2)
  let rel := ((SigmaAt.uniform (α := α) _ (SigmaDef.ordinalPair.{u} (some (0 : Fin 2)) none)).conj
    (SigmaAt.appConst (none : V) (some 1) ⟨G,Gmem⟩)).ex
  refine ⟨g ∘ f,gi.comp fi,rel.congr (fun v => ?_),?_⟩
  · constructor
    · rintro ⟨z,⟨ho,ez⟩,ev⟩
      change (v 0).1.IsOrdinal at ho
      let i : Index α := ⟨(v 0).1.rank,(ordinal_mem_level _ _).1 (by rw [ordinal_rank_eq ho]; exact (v 0).2)⟩
      change z.1 = code (point i.1) at ez
      change (v 1).1 = valueAt G z.1 at ev
      exact ⟨i,(ordinal_rank_eq ho).symm,ev.trans ((congrArg (valueAt G) ez).trans (val (f i)))⟩
    · rintro ⟨i,ei,ev⟩
      let z : (level α).toSet := ⟨coords (f i),level_mono lt.le (coords_mem _)⟩
      refine ⟨z,⟨ei ▸ Constructible.ordinal_isOrdinal _,?_⟩,ev.trans (val _).symm⟩
      change z.1 = code (point (v 0).1.rank)
      rw [ei,ord,rank_ordinal]; rfl
  · let p := predTerm.{u}.eval ![ordinal ν,code q]
    have nc : code q ∈ level α := Closed.pairCode (level_closed α)
      ((ordinal_mem_level _ _).2 ((le_max_left _ _).trans_lt (small.trans θlt)))
      ((ordinal_mem_level _ _).2 ((le_max_right _ _).trans_lt (small.trans θlt)))
    have nν : ordinal ν ∈ level α := (ordinal_mem_level _ _).2 θlt
    have pm : p ∈ level α := Closed.term (level_closed α) predTerm ![ordinal ν,code q] (fun i => by fin_cases i <;> assumption)
    let t : Term (Fin 2) := (Term.var 0).image ((Term.var (some (1 : Fin 2))).app Term.bound)
    have eq : t.eval ![p,G] = ZFSet.range (fun i : Index α => ord (g (f i))) := by
      apply ZFSet.ext; intro z
      simp only [t,Term.eval_image,ZFSet.mem_range,Term.eval_app]
      constructor
      · rintro ⟨a,ea⟩
        obtain ⟨b,_,be,eb⟩ := (mem_predTerm ν q a.1).1 a.2
        obtain ⟨i,hi,ei⟩ := before_point.1 be
        let k : Index α := ⟨i,hi⟩
        have ex : coords (f k) = a.1 := (congrArg code ei).trans eb
        exact ⟨k,(val (f k)).symm.trans ((congrArg (valueAt G) ex).trans ea)⟩
      · rintro ⟨i,rfl⟩
        have hp : coords (f i) ∈ p := (mem_predTerm ν q _).2 ⟨point i.1,bound' i,before_points.2 i.2,rfl⟩
        exact ⟨⟨coords (f i),hp⟩,val (f i)⟩
    exact eq ▸ Closed.term (level_closed α) t ![p,G] (fun i => by fin_cases i <;> assumption)

/-- At a limit α, earlier instances give a Σ₁ surjection ωα → (ωα)². -/
def limitEnumeration {α : Ordinal.{u}} (lim : Order.IsSuccLimit α) (earlier : ∀ γ < α, Enumeration γ) : Enumeration α := by
  classical
  by_cases h : ClosedAt (ω*α)
  · exact Enumeration.ofClosed _ h
  · have lt := lt_of_le_of_ne (bound (ω*α)) (fun e => h (closed_of_max _ e))
    let h := (Ordinal.lt_mul_of_limit lim).1 lt
    let E := earlier h.choose h.choose_spec.1
    exact (limitCompression h.choose_spec.1 E h.choose_spec.2).enumeration h.choose_spec.1 E

end
end Square.Jensen.OrdinalPairs
