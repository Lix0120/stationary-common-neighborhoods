import StationaryPH.Threading.Names.Equations

namespace Threading.EntryCode
open Set Forcing Forcing.SetFormula Extraction.InternalSets
universe u
variable {K B : Type u} [LinearOrder K] [AddCommGroup B] (v : EntryCode K B)
variable {M : Set ZFSet.{u}} (hM : Transitive M) (ρ : α → M)

include hM in
omit [AddCommGroup B] in
theorem total_graph (ψ : One (univ : Set K) B) {d g : α}
    (hd : (ρ d).1 = v.coordinates) (hg : (ρ g).1 = subsetCode v.one (oneGraph ψ)) :
    (totalRowsF d g).Realize ρ := by
  rw [realize_totalRowsF hM,hd,hg]
  rintro _ h
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp h
  let c := ψ ⟨i.1,trivial⟩ i.2
  exact ⟨v.one ⟨i.1,i.2,c⟩,ZFSet.mem_range.mpr ⟨c,rfl⟩,(v.mem_one ψ _).mpr rfl⟩

private theorem triple_occupied (ψ : One (univ : Set K) B) (Φ : Total K B)
    {i : RowPair K} {s : Finset (Iio i.1.1)} (z : Violation i s B) :
    (∀ t ∈ v.triple z, t ∈ subsetCode v.one (oneGraph ψ) ∨ t ∈ subsetCode v.two (twoGraph Φ)) ↔
      Φ ⟨i.1.1,trivial⟩ ⟨i.1.2,trivial⟩ i.2 z.x = z.value ∧
        ψ ⟨i.1.1,trivial⟩ z.x = z.first ∧ ψ ⟨i.1.2,trivial⟩ ⟨z.x.val,z.x.prop.trans i.2⟩ = z.second := by
  constructor
  · intro H
    have h (k : Fin 3) := H _ (ZFSet.mem_range.mpr ⟨k,rfl⟩)
    exact ⟨(v.mem_two Φ _).mp ((h 0).resolve_left (v.two_not_one _ _)),
      (v.mem_one ψ _).mp ((h 1).resolve_right (v.one_not_two _ _)),
      (v.mem_one ψ _).mp ((h 2).resolve_right (v.one_not_two _ _))⟩
  · rintro ⟨hv,ha,hb⟩ _ ht
    obtain ⟨k,rfl⟩ := ZFSet.mem_range.mp ht
    fin_cases k
    · exact Or.inr ((v.mem_two Φ _).mpr hv)
    · exact Or.inl ((v.mem_one ψ _).mpr ha)
    · exact Or.inl ((v.mem_one ψ _).mpr hb)

include hM in
theorem trivial_graph_iff (ψ : One (univ : Set K) B) (Φ : Total K B) {d g f : α}
    (hd : (ρ d).1 = v.rows) (hg : (ρ g).1 = subsetCode v.one (oneGraph ψ))
    (hf : (ρ f).1 = subsetCode v.two (twoGraph Φ)) :
    (trivialRowsF d g f).Realize ρ ↔ Trivializes Φ ψ := by
  classical
  rw [realize_trivialRowsF hM,hd,hg,hf]
  constructor
  · intro h a b hab
    let i : RowPair K := ⟨(a.val,b.val),hab⟩
    obtain ⟨s,hs,H⟩ := h (v.row i) (ZFSet.mem_range.mpr ⟨i,rfl⟩)
    obtain ⟨s,rfl⟩ := ZFSet.mem_range.mp hs
    change rowClass _ = rowClass (res hab.le (ψ b) - ψ a)
    apply (rowClass_eq_iff _ _).mpr
    apply s.finite_toSet.subset
    intro x hx
    by_contra hn
    let z : Violation i s B := ⟨x,hn,ψ a x,ψ b ⟨x.val,x.prop.trans hab⟩,Φ a b hab x,hx⟩
    exact H (v.triple z) (ZFSet.mem_range.mpr ⟨z,rfl⟩) ((v.triple_occupied ψ Φ z).mpr ⟨rfl,rfl,rfl⟩)
  · rintro h _ hb
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hb
    let a : (univ : Set K) := ⟨i.1.1,trivial⟩
    let b : (univ : Set K) := ⟨i.1.2,trivial⟩
    have fin := (rowClass_eq_iff (Φ a b i.2) (res i.2.le (ψ b) - ψ a)).mp (h a b i.2)
    refine ⟨v.exceptions i fin.toFinset,ZFSet.mem_range.mpr ⟨fin.toFinset,rfl⟩,?_⟩
    rintro _ hz all
    obtain ⟨z,rfl⟩ := ZFSet.mem_range.mp hz
    obtain ⟨hv,ha,hb⟩ := (v.triple_occupied ψ Φ z).mp all
    apply z.outside (fin.mem_toFinset.mpr ?_)
    change Φ a b i.2 z.x ≠ ψ b ⟨z.x.val,z.x.prop.trans i.2⟩ - ψ a z.x
    exact fun e => z.ne (hv.symm.trans (e.trans (congrArg₂ (· - ·) hb ha)))

end Threading.EntryCode
