import StationaryPH.Forcing.ElementaryChoice
import StationaryPH.Forcing.InternalWellFounded
import StationaryPH.Forcing.SeedComplete

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {α : Type}

def finiteSetF (ω s : α) : Fml α :=
  exIn ω fun i n => exSets fun j g => allIn (j (i s)) fun k z =>
    exIn (k (j n)) fun l a => isValue (l z) (l (k g)) a

theorem mem_natCode_iff (n : ℕ) (z : ZFSet.{u}) :
    z ∈ natCode n ↔ ∃ i : Fin n, natCode i.val = z := by
  induction n with
  | zero => change z ∈ (∅ : ZFSet) ↔ _; simp
  | succ n ih =>
    rw [Coding.natCode_succ,ZFSet.mem_insert_iff,ih]
    refine ⟨?_,?_⟩
    · rintro (h | ⟨i,hi⟩)
      · exact ⟨Fin.last n,h.symm⟩
      · exact ⟨i.castSucc,hi⟩
    · rintro ⟨i,h⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.2) with h' | h'
      · exact Or.inr ⟨⟨i.1,h'⟩,h⟩
      · exact Or.inl (h' ▸ h.symm)

theorem ZFCMinus.finiteRange_mem {I : Type*} [Finite I] [Small.{u} I] (W : ZFCMinus M)
    (f : I → ZFSet.{u}) (hf : ∀ i, f i ∈ M) : ZFSet.range f ∈ M := by
  classical
  letI := Fintype.ofFinite I
  have sub (s : Finset I) : ZFSet.range (fun i : s => f i.1) ∈ M := by
    induction s using Finset.induction_on with
    | empty =>
      have eq : ZFSet.range (fun i : (∅ : Finset I) => f i.1) = ∅ := by ext z; simp [ZFSet.mem_range]
      rw [eq]; exact W.empty_mem
    | @insert x s hx ih =>
      have eq : ZFSet.range (fun i : (insert x s : Finset I) => f i.1) = insert (f x) (ZFSet.range (fun i : s => f i.1)) := by
        ext z
        rw [ZFSet.mem_range,ZFSet.mem_insert_iff,ZFSet.mem_range]
        constructor
        · rintro ⟨⟨i,hi⟩,h⟩
          rcases Finset.mem_insert.1 hi with rfl | h'
          · exact Or.inl h.symm
          · exact Or.inr ⟨⟨i,h'⟩,h⟩
        · rintro (rfl | ⟨i,h⟩)
          · exact ⟨⟨x,Finset.mem_insert_self ..⟩,rfl⟩
          · exact ⟨⟨i.1,Finset.mem_insert_of_mem i.2⟩,h⟩
      rw [eq]; exact W.insert_mem (hf x) ih
  have eq : ZFSet.range (fun i : (Finset.univ : Finset I) => f i.1) = ZFSet.range f := by ext z; simp [ZFSet.mem_range]
  exact eq ▸ sub Finset.univ

/-- Finiteness is absolute for transitive models of ZFC⁻. -/
theorem realize_finiteSetF (W : ZFCMinus M) (ρ : α → M) (ω s : α) (hω : (ρ ω).1 = ZFSet.omega) :
    (finiteSetF ω s).Realize ρ ↔ (ρ s).1.toSet.Finite := by
  simp only [finiteSetF,realize_exIn W.transitive,realize_exSets,realize_allIn W.transitive,realize_isValue W.transitive,
    extend,Sum.elim_inl,Sum.elim_inr,exists_prop,hω,← range_natCode_omega,ZFSet.mem_range,exists_exists_eq_and]
  constructor
  · rintro ⟨_,hn,g,cover⟩
    obtain ⟨n,rfl⟩ := hn
    let f (i : Fin n) := valueAt g.1 (natCode i.1)
    apply (finite_range f).subset
    intro x hx
    obtain ⟨a,ha,h⟩ := cover x hx
    obtain ⟨i,rfl⟩ := (mem_natCode_iff n a).1 ha
    exact ⟨i,h.symm⟩
  · intro hs
    let d := (ρ s).1
    letI : Fintype d.toSet := hs.fintype
    let n := Fintype.card d.toSet
    let e : Fin n ≃ d.toSet := (Fintype.equivFin _).symm
    let g := graph (fun i : Fin n => natCode.{u} i.1) (fun i => (e i).val)
    have hg : g ∈ M := W.finiteRange_mem _ (fun i => W.pairCode_mem
      (W.transitive W.infinity (range_natCode_omega ▸ ZFSet.mem_range.2 ⟨i.1,rfl⟩))
      (W.transitive (ρ s).2 (e i).2))
    refine ⟨natCode n,⟨n,rfl⟩,⟨g,hg⟩,fun z hz => ?_⟩
    let i := e.symm ⟨z,hz⟩
    refine ⟨natCode i.1,(mem_natCode_iff n _).2 ⟨i,rfl⟩,?_⟩
    change z = valueAt g (natCode i.1)
    rw [show valueAt g (natCode i.1) = (e i).1 from valueAt_graph (v := fun i : Fin n => natCode i.1) (f := fun i => (e i).val) (fun _ _ h => Fin.ext (Coding.natCode_injective h)) i]
    exact (congrArg Subtype.val (e.apply_symm_apply (⟨z,hz⟩ : d.toSet))).symm

end
end Forcing.SetFormula
