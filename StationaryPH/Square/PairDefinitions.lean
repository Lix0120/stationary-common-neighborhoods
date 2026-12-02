import StationaryPH.Square.PairHistory

namespace Square.Jensen
open Set Function
open Constructible (ordinal rank_ordinal ordinal_rank_eq ordinal_isOrdinal)
open scoped Ordinal
open private Auxiliary.previousTerm Auxiliary.previous_eq from StationaryPH.Square.AuxiliaryHistory
open private CanonicalOrder.bOrdinal from StationaryPH.Square.InitialSegments
universe u
noncomputable section

def auxHistory : RudHistory.{u} := ⟨aux,Auxiliary.previousTerm,Auxiliary.previous_eq⟩

namespace SigmaDef
variable {ι : Type}

theorem ordinalVar (i : ι) : SigmaDef (fun _ _ v => (v i).1.IsOrdinal : Pred.{u} ι) :=
  (ofDelta (.pure (CanonicalOrder.bOrdinal.{u} i).choose)).congr
    fun _ _ v => (CanonicalOrder.bOrdinal i).choose_spec (fun j => (v j).1)

/-- The parameters i and y satisfy y = H(i), where i is an ordinal. -/
theorem state (H : RudHistory.{u}) (i y : ι) :
    SigmaDef (fun _ _ v => (v i).1.IsOrdinal ∧ (v y).1 = H.state (v i).1.rank) := by
  let g : Fin 3 → Option ι := ![none,some i,some y]
  let φ := H.bounded_history.choose.map g
  let R : Pred.{u} ι := fun α _ v => ∃ d : (level α).toSet, H.valid d.1 (v i).1 ∧ (v y).1 = H.previous d.1 (v i).1
  have hR : SigmaDef R := by
    refine ⟨.pure φ,fun α _ _ v => exists_congr fun d => ?_⟩
    apply (Delta.eval_map _ _ _).trans (H.bounded_history.choose_spec _)
  apply ((ordinalVar i).conj hR).congr
  intro α A v
  apply and_congr_right; intro ord
  let θ := (v i).1.rank
  have e : ordinal θ = (v i).1 := ordinal_rank_eq ord
  have lt : θ < ω*α := (ordinal_mem_level α θ).1 (e ▸ (v i).2)
  constructor
  · rintro ⟨d,hd,hy⟩
    have he : H.previous d.1 (v i).1 = H.state θ := by rw [← e]; exact H.eq_state (e ▸ hd)
    exact hy.trans he
  · intro hy
    exact ⟨⟨H.graph θ,H.graph_mem lt⟩,e ▸ H.valid_graph θ,e ▸ hy.trans (H.eq_state (H.valid_graph θ)).symm⟩

/-- The parameter-free Σ₁ graph of Gödel's increasing pairing enumeration. -/
theorem ordinalPair (i y : ι) :
    SigmaDef (fun _ _ v => (v i).1.IsOrdinal ∧ (v y).1 = OrdinalPairs.code (OrdinalPairs.point (v i).1.rank) : Pred.{u} ι) :=
  state OrdinalPairs.history i y

theorem auxLevel (i y : ι) :
    SigmaDef (fun _ _ v => (v i).1.IsOrdinal ∧ (v y).1 = aux (v i).1.rank : Pred.{u} ι) :=
  state auxHistory i y

end SigmaDef

namespace OrdinalPairs
/-- The ordinals whose square is enumerated before θ. -/
def ClosedAt (θ : Ordinal.{u}) := ∀ p : Pair.{u}, max p.1 p.2 < θ → ∃ i < θ, point i = p

theorem closed_cardinal (κ : Cardinal.{u}) (h : Cardinal.aleph0 ≤ κ) : ClosedAt κ.ord :=
  fun _ hp => at_cardinal h hp

theorem closed_of_max (θ : Ordinal.{u}) (h : max (point θ).1 (point θ).2 = θ) : ClosedAt θ := by
  intro p hp
  apply before_point.1
  exact (Forcing.SetFormula.OrdinalPairing.before_iff _ _).2 (Or.inl (by rw [h]; exact hp))

theorem closed_iff_max {θ : Ordinal.{u}} :
    ClosedAt θ ↔ max (point θ).1 (point θ).2 = θ := by
  refine ⟨fun h => le_antisymm (bound θ) (le_of_not_gt ?_),closed_of_max θ⟩
  intro lt
  obtain ⟨i,hi,ei⟩ := h (point θ) lt
  exact distinct hi ei

/-- Jensen's Lemma 2.10.1 at an ordinal closed under Gödel pairing. -/
theorem sigma_pairing {α : Ordinal.{u}} (closed : ClosedAt (ω*α)) :
    ∃ R : SigmaDef.Pred.{u} (Fin 2), SigmaDef R ∧
      (∀ x : (level α).toSet, x.1.IsOrdinal → ∃! y : (level α).toSet, R α ∅ ![x,y]) ∧
      ∀ i j : Ordinal.{u}, i < ω*α → j < ω*α → ∃ (x y : (level α).toSet),
        x.1.IsOrdinal ∧ y.1 = ZFSet.pair (ordinal i) (ordinal j) ∧ R α ∅ ![x,y] := by
  refine ⟨_,SigmaDef.ordinalPair (0 : Fin 2) 1,?_,?_⟩
  · intro x hx
    have lt := (ordinal_mem_level α x.1.rank).1 (show ordinal x.1.rank ∈ level α from by rw [ordinal_rank_eq hx]; exact x.2)
    exact ⟨⟨_,history.state_mem lt⟩,⟨hx,rfl⟩,fun _ hy => Subtype.ext hy.2⟩
  · intro i j hi hj
    obtain ⟨ξ,hξ,e⟩ := closed (i,j) (max_lt hi hj)
    exact ⟨⟨ordinal ξ,(ordinal_mem_level _ _).2 hξ⟩,⟨_,history.state_mem hξ⟩,ordinal_isOrdinal _,
      congrArg code e,⟨ordinal_isOrdinal _,by change code (point ξ) = code (point (ordinal ξ).rank); rw [rank_ordinal]⟩⟩

end OrdinalPairs
end
end Square.Jensen
