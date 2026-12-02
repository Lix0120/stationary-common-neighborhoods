import StationaryPH.Levy.Embedding
import StationaryPH.Forcing.ElementaryChoice

namespace Levy
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {ν : Cardinal.{u}} {M : Set ZFSet.{u}}

/-- Adjoin a value at a coordinate outside the domain of a condition. -/
theorem Valid.insert_entry {l h p a i b : ZFSet.{u}} (hp : Valid ν l h p) (hν : ℵ₀ ≤ ν)
    (ha : a ∈ h) (hl : a ∉ l) (hi : i ∈ ordinalSet ν) (hb : b ∈ a) (hf : ∀ y, tag a i y ∉ p) :
    Valid ν l h (insert (tag a i b) p) := by
  let t := tag a i b
  have singleton : ({t} : ZFSet.{u}) = ZFSet.range (fun _ : PUnit.{u+1} => t) := by
    apply ZFSet.ext; intro z; simp [ZFSet.mem_range,eq_comm]
  have hs : size ({t} : ZFSet.{u}) < ν := by
    rw [singleton]; exact (card_range_le _).trans_lt (by simpa using one_lt_aleph0.trans_le hν)
  have union : insert t p = ({t} : ZFSet) ∪ p := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_insert_iff,ZFSet.mem_union,ZFSet.mem_singleton]
  refine ⟨union ▸ (size_union_le _ _).trans_lt (add_lt_of_lt hν hs hp.small),?_,?_⟩
  · intro z hz; rcases ZFSet.mem_insert_iff.1 hz with rfl|h
    · exact ⟨a,ha,hl,i,hi,b,hb,rfl⟩
    · exact hp.entry _ h
  · intro k x y hx hy
    rcases ZFSet.mem_insert_iff.1 hx with hx|hx <;> rcases ZFSet.mem_insert_iff.1 hy with hy|hy
    · exact (ZFSet.pair_inj.1 hx).2.trans (ZFSet.pair_inj.1 hy).2.symm
    · exact (hf y (by unfold tag; rwa [← (ZFSet.pair_inj.1 hx).1])).elim
    · exact (hf x (by unfold tag; rwa [← (ZFSet.pair_inj.1 hy).1])).elim
    · exact hp.functional k x y hx hy

theorem separative (modM : ZFCMinus M) (hν : ℵ₀ ≤ ν) {l h : ZFSet.{u}}
    (hh : h ∈ M) (hd : ordinalSet ν ∈ M)
    (htwo : ∀ a ∈ h, a ∉ l → ∀ b ∈ a, ∃ c ∈ a, c ≠ b) :
    Forcing.Separative (collapse modM ν (aleph0_pos.trans_le hν) l h).Condition := by
  let D := collapse modM ν (aleph0_pos.trans_le hν) l h
  intro p q hn
  obtain ⟨z,hz,hp⟩ : ∃ z ∈ D.code q, z ∉ D.code p := by
    by_contra! H; exact hn (fun _ hz => H _ hz)
  have vq := (mem_carrier.1 (D.code_mem q)).2
  obtain ⟨a,ha,hl,i,hi,b,hb,rfl⟩ := vq.entry z hz
  by_cases hex : ∃ y, tag a i y ∈ D.code p
  · obtain ⟨y,hy⟩ := hex
    refine ⟨p,le_rfl,fun s hs hsq => ?_⟩
    have hv := (mem_carrier.1 (D.code_mem s)).2
    have he := hv.functional _ _ _ (hs hy) (hsq hz)
    exact hp (he ▸ hy)
  · obtain ⟨b',hb',hne⟩ := htwo a ha hl b hb
    have H := mem_carrier.1 (D.code_mem p)
    have hm := modM.transitive hh ha
    have htag := modM.pairCode_mem (modM.pairCode_mem hm (modM.transitive hd hi)) (modM.transitive hm hb')
    let t := tag a i b'
    have hm' : insert t (D.code p) ∈ M := modM.insert_mem htag H.1
    let ht : insert t (D.code p) ∈ D.carrier := mem_carrier.2 ⟨hm',H.2.insert_entry hν ha hl hi hb' (not_exists.1 hex)⟩
    let r := D.ofMem _ ht
    have hr : D.code r = insert t (D.code p) := D.code_ofMem _ _
    refine ⟨r,fun z hz => hr ▸ ZFSet.mem_insert_of_mem _ hz,fun s hs hsq => ?_⟩
    exact hne ((mem_carrier.1 (D.code_mem s)).2.functional _ _ _ (hs (hr ▸ ZFSet.mem_insert _ _)) (hsq hz))

namespace Embedding
variable {κ : Cardinal.{u}} {N : Set ZFSet.{u}} (E : Embedding ν κ M N)

theorem image_ordinal : E.image.IsOrdinal := by
  let ρ := fun _ : Unit => (⟨_,E.kappa_mem⟩ : M)
  exact (realize_ordinalF E.target.transitive (E.j ∘ ρ) ()).1
    ((E.j.map_formula _ ρ).2 ((realize_ordinalF E.source.transitive ρ ()).2 (ordinalSet_isOrdinal κ)))

theorem separative_tail : Separative E.cut.Q.Condition := by
  apply separative E.target E.infinite E.cut.upper_mem E.cut.index_mem
  intro a ha hl b _
  have hs : ordinalSet κ ⊆ a := ((E.image_ordinal.mem ha).not_mem_iff_subset (ordinalSet_isOrdinal κ)).1 hl
  have hn : Nontrivial κ.ord.toType := by
    letI : Infinite κ.ord.toType := Cardinal.infinite_iff.2 ((mk_ord_toType κ).symm ▸ (E.infinite.trans E.lt.le))
    infer_instance
  obtain ⟨i,j,hij⟩ := exists_pair_ne κ.ord.toType
  have h (x : κ.ord.toType) : ordinalValue x ∈ a := hs (ZFSet.mem_range.2 ⟨x,rfl⟩)
  by_cases hi : ordinalValue i = b
  · exact ⟨_,h j,fun he => hij (ordinalValue_injective (hi.trans he.symm))⟩
  · exact ⟨_,h i,hi⟩

end Embedding
end
end Levy
