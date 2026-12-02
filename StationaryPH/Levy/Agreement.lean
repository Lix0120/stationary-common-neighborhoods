import StationaryPH.Levy.GroundPower
import StationaryPH.Levy.ShortSequences

namespace Levy
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {ν κ : Cardinal.{u}}

def HasOrdinalSequences (V : Set ZFSet.{u}) (ν κ : Cardinal.{u}) :=
  ∀ δ : Ordinal.{u}, δ < ν.ord → ∀ f : δ.toType → κ.ord.toType, graph ordinalValue (vertex κ ∘ f) ∈ V

theorem valid_mem_of_ordinalSequences (v : ZFCMinus V) (H : HasOrdinalSequences V ν κ)
    (hk : ordinalSet κ ∈ V) (hlt : ν < κ) {p : ZFSet.{u}}
    (hp : Valid ν (ordinalSet ν) (ordinalSet κ) p) : p ∈ V := by
  let δ := (size p).ord
  have hd : δ < ν.ord := ord_lt_ord.2 hp.small
  let e := Ordinal.principalSegToType (hd.trans (ord_lt_ord.2 hlt))
  have hdV : ZFSet.range (ordinalValue (K := δ.toType)) ∈ V := (range_ordinalValue_principal e).symm ▸
    v.transitive hk (ZFSet.mem_range.2 ⟨e.top,rfl⟩)
  obtain ⟨index⟩ : Nonempty (δ.toType ≃ Shrink.{u} p.toSet) := Cardinal.eq.1 (mk_ord_toType (size p))
  let z (j : δ.toType) := groundElement p (index j)
  have hz (j) : z j ∈ p := ((equivShrink _).symm (index j)).2
  have hsub := (ordinalSet_isOrdinal κ).subset_of_mem
    (mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal ν) ((size_ordinalSet ν).trans_lt hlt))
  have repr (j : δ.toType) : ∃ a i b : κ.ord.toType, z j = tag (vertex κ a) (vertex κ i) (vertex κ b) := by
    obtain ⟨a,ha,_,i,hi,b,hb,h⟩ := hp.entry _ (hz j)
    obtain ⟨a',ea⟩ := ZFSet.mem_range.1 ha
    obtain ⟨i',ei⟩ := ZFSet.mem_range.1 (hsub hi)
    obtain ⟨b',eb⟩ := ZFSet.mem_range.1 ((ordinalSet_isOrdinal κ).mem_trans hb ha)
    exact ⟨a',i',b',by simpa only [ea,ei,eb] using h⟩
  choose a i b he using repr
  have row (f : δ.toType → κ.ord.toType) : Term V ordinalValue (vertex κ ∘ f) := by
    let g := graph ordinalValue (vertex κ ∘ f)
    have t : Term V ordinalValue (fun x : δ.toType => valueAt g (ordinalValue x)) := .app (.param (H δ hd f)) .input
    simpa only [g,valueAt_graph ordinalValue_injective] using t
  have hi := v.termImage_mem hdV (Term.pair (.pair (row a) (row i)) (row b))
  have eq : p = ZFSet.range z := by
    apply ZFSet.ext; intro x; rw [ZFSet.mem_range]
    exact ⟨fun hx => ⟨index.symm (equivShrink _ ⟨x,hx⟩),by simp [z,groundElement]⟩,fun ⟨j,h⟩ => h ▸ hz j⟩
  have hz' : z = fun j => tag (vertex κ (a j)) (vertex κ (i j)) (vertex κ (b j)) := funext he
  rw [eq, hz']
  exact hi

theorem ground_eq_internal (v : ZFCMinus V) (H : HasOrdinalSequences V ν κ) (hk : ordinalSet κ ∈ V)
    (hlt : ν < κ) : Embedding.ground (ν := ν) (κ := κ) = carrier V ν (ordinalSet ν) (ordinalSet κ) := by
  apply ZFSet.ext; intro x; rw [Embedding.ground,mem_carrier,mem_carrier]
  exact ⟨fun h => ⟨valid_mem_of_ordinalSequences v H hk hlt h.2,h.2⟩,fun h => ⟨trivial,h.2⟩⟩

theorem ground_mem_iff_sequences (v : ZFCMinus V) (pw : HasPowerSet V) (hreg : κ.IsRegular)
    (hk : ordinalSet κ ∈ V) (hlt : ν < κ) :
    Embedding.ground (ν := ν) (κ := κ) ∈ V ↔ HasOrdinalSequences V ν κ := by
  refine ⟨fun hp _ h f => graph_mem_of_collapse v hreg hlt hp h f,fun h => ?_⟩
  have hn := v.transitive hk (mem_of_ordinal_of_size_lt (ordinalSet_isOrdinal ν) ((size_ordinalSet ν).trans_lt hlt))
  rw [ground_eq_internal v h hk hlt]
  exact carrier_mem v pw hn hn hk

theorem hereditary_ground_of_sequences (v : ZFCMinus V) (pw : HasPowerSet V) (hreg : κ.IsRegular) (H : StrongLimitIn V κ)
    (hk : ordinalSet κ ∈ V) (hlt : ν < κ) (hs : HasOrdinalSequences V ν κ) :
    Embedding.ground (ν := ν) (κ := κ) ∈ hereditarySets V κ.ord.toType :=
  hereditary_conditions_in v H hreg hlt hk ((ground_mem_iff_sequences v pw hreg hk hlt).2 hs)
    (fun _ hp => (mem_carrier.1 hp).2)

end
end Levy
