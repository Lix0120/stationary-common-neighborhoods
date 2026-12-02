import StationaryPH.Iteration.IntrinsicCollapseGroup
import StationaryPH.Iteration.FiniteFormula
import Mathlib.Algebra.DirectSum.Basic

namespace Threading.GroupIn
open Set Cardinal Forcing Forcing.SetFormula Extraction.InternalSets Levy
universe u
noncomputable section
open scoped Classical
variable {I : Type u} {A : I → Type u} [∀ i, AddCommGroup (A i)]
variable (idx : I ↪ ZFSet.{u}) (v : ∀ i, A i ↪ ZFSet.{u})

def cells := ZFSet.range (fun z : Σ i, A i => ZFSet.pair (idx z.1) (v z.1 z.2))
def zeros := ZFSet.range (fun i => ZFSet.pair (idx i) (v i 0))

def vectorCode (f : Π₀ i, A i) := ZFSet.range (fun i : (f.support : Set I) => ZFSet.pair (idx i.1) (v i.1 (f i.1)))

omit [∀ i, AddCommGroup (A i)] in
theorem cell_mem {i : I} {z : ZFSet.{u}} : ZFSet.pair (idx i) z ∈ cells idx v ↔ ∃ x : A i, v i x = z := by
  constructor
  · rintro h
    obtain ⟨⟨j,x⟩,e⟩ := ZFSet.mem_range.1 h
    obtain ⟨ij,ex⟩ := ZFSet.pair_inj.1 e
    obtain rfl := idx.injective ij
    exact ⟨x,ex⟩
  · rintro ⟨x,rfl⟩; exact ZFSet.mem_range.2 ⟨⟨i,x⟩,rfl⟩

theorem vector_edge (f : Π₀ i, A i) (i : I) (z : ZFSet.{u}) :
    ZFSet.pair (idx i) z ∈ vectorCode idx v f ↔ f i ≠ 0 ∧ v i (f i) = z := by
  constructor
  · intro h
    obtain ⟨⟨j,hj⟩,e⟩ := ZFSet.mem_range.1 h
    obtain ⟨ij,ex⟩ := ZFSet.pair_inj.1 e
    obtain rfl := idx.injective ij
    exact ⟨DFinsupp.mem_support_iff.1 hj,ex⟩
  · rintro ⟨h,rfl⟩; exact ZFSet.mem_range.2 ⟨⟨i,DFinsupp.mem_support_iff.2 h⟩,rfl⟩

theorem vectorCode_injective : Function.Injective (vectorCode idx v) := by
  intro f g e; ext i
  by_cases h : f i = 0
  · by_contra! ne
    have h' : g i ≠ 0 := by simpa [h] using Ne.symm ne
    have m := (vector_edge idx v g i _).2 ⟨h',rfl⟩
    rw [←e,vector_edge] at m; exact m.1 h
  · have m := (vector_edge idx v f i _).2 ⟨h,rfl⟩
    rw [e,vector_edge] at m; exact (v i).injective m.2.symm

private def sparse (ω z s : Fin 3) : Fml (Fin 3) :=
  (finiteSetF ω s ⊓ functionF s) ⊓ allIn s fun k t => (isMem t (k z)).not

private theorem exists_vector_of_sparse (d : ZFSet.{u}) (sub : d ⊆ cells idx v) (fin : d.toSet.Finite)
    (func : Functional d) (zero : ∀ y ∈ d, y ∉ zeros idx v) : ∃ f : Π₀ i, A i, vectorCode idx v f = d := by
  let fetch (i : I) : A i := if H : ∃ x : A i, ZFSet.pair (idx i) (v i x) ∈ d then H.choose else 0
  have dec (i : I) {x : A i} (hx : ZFSet.pair (idx i) (v i x) ∈ d) : fetch i = x := by
    have H : ∃ x : A i, ZFSet.pair (idx i) (v i x) ∈ d := ⟨x,hx⟩
    exact (show (if h : ∃ x : A i, ZFSet.pair (idx i) (v i x) ∈ d then h.choose else 0) = x by
      rw [dif_pos H]; exact (v i).injective (func _ _ _ H.choose_spec hx))
  have positive (i : I) {x : A i} (hx : ZFSet.pair (idx i) (v i x) ∈ d) : x ≠ 0 := by
    rintro rfl; exact zero _ hx (ZFSet.mem_range.2 ⟨i,rfl⟩)
  have act (i : I) (hi : fetch i ≠ 0) : ZFSet.pair (idx i) (v i (fetch i)) ∈ d := by
    unfold fetch at hi ⊢
    split
    · exact Exists.choose_spec ‹_›
    · exact (hi (dif_neg ‹_›)).elim
  letI : Fintype d.toSet := fin.fintype
  choose tag eq using fun z : d.toSet => ZFSet.mem_range.1 (sub z.2)
  let F := Finset.univ.image (fun z : d.toSet => (tag z).1)
  let f : Π₀ i, A i := ⟨fetch,Trunc.mk ⟨F.val,fun i => by
    by_cases hi : fetch i = 0
    · exact Or.inr hi
    · let z : d.toSet := ⟨_,act i hi⟩
      have eq' := ZFSet.pair_inj.1 (eq z)
      exact Or.inl (Finset.mem_image.2 ⟨z,Finset.mem_univ _,idx.injective eq'.1⟩)⟩⟩
  refine ⟨f,ZFSet.ext fun z => ⟨?_,?_⟩⟩
  · intro hz
    obtain ⟨⟨i,hi⟩,rfl⟩ := ZFSet.mem_range.1 hz
    exact act i (DFinsupp.mem_support_iff.1 hi)
  · intro hz
    obtain ⟨⟨i,x⟩,rfl⟩ := ZFSet.mem_range.1 (sub hz)
    have e : f i = x := dec i hz
    exact (vector_edge idx v f i _).2 ⟨e ▸ positive i hz,congrArg (v i) e⟩

theorem vector_carrier_mem {V : Set ZFSet.{u}} (W : ZFCMinus V) (pw : HasPowerSet V)
    (hc : cells idx v ∈ V) (hz : zeros idx v ∈ V) : ZFSet.range (vectorCode idx v) ∈ V := by
  let B := powerIn V (cells idx v)
  let T := B.sep (fun s => s.toSet.Finite ∧ Functional s ∧ ∀ y ∈ s, y ∉ zeros idx v)
  have H : T ∈ V := by
    let φ := sparse 0 1 2
    let e : Fin 3 → Unit ⊕ Fin 2 := ![.inr 0,.inr 1,.inl ()]
    apply W.toSeparation.sep_mem W.transitive (φ.relabel e) ![⟨_,W.infinity⟩,⟨_,hz⟩] (pw _ hc)
    intro s _
    rw [FirstOrder.Language.Formula.realize_relabel]
    let η := Sum.elim (fun _ : Unit => s) (![⟨_,W.infinity⟩,⟨_,hz⟩] : Fin 2 → V) ∘ e
    change φ.Realize η ↔ _
    simp only [φ,sparse,FirstOrder.Language.Formula.realize_inf,realize_finiteSetF W η 0 2 rfl,realize_functionF W,
      realize_allIn W.transitive,FirstOrder.Language.Formula.realize_not,realize_isMem,extend,Sum.elim_inl,Sum.elim_inr]
    exact and_assoc
  have eq : ZFSet.range (vectorCode idx v) = T := by
    apply ZFSet.ext; intro z
    rw [ZFSet.mem_range,ZFSet.mem_sep]
    constructor
    · rintro ⟨f,rfl⟩
      let d := vectorCode idx v f
      have sub : d ⊆ cells idx v := by intro x h; obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 h; exact ZFSet.mem_range.2 ⟨⟨i.1,f i.1⟩,rfl⟩
      let b (i : (f.support : Set I)) := ZFSet.pair (idx i.1) (v i.1 (f i.1))
      have fv : d.toSet.Finite := (finite_range b).subset fun z hz => ZFSet.mem_range.1 hz
      have md : d ∈ V := W.finiteRange_mem b (fun i => W.transitive hc (ZFSet.mem_range.2 ⟨⟨i.1,f i.1⟩,rfl⟩))
      refine ⟨mem_powerIn.2 ⟨sub,md⟩,fv,?_,?_⟩
      · intro i x y hx hy
        obtain ⟨t,e⟩ := ZFSet.mem_range.1 hx
        obtain ⟨hi,ex⟩ := ZFSet.pair_inj.1 e
        change idx t.1 = i at hi; subst i
        exact ex.symm.trans ((vector_edge idx v f _ _).1 hy).2
      · intro y hy hm
        obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hm
        obtain ⟨ne,eq⟩ := (vector_edge idx v f i _).1 hy
        exact ne ((v i).injective eq)
    · rintro ⟨sub,fin,func,zero⟩
      exact exists_vector_of_sparse idx v z (mem_powerIn.1 sub).1 fin func zero
  exact eq.symm ▸ H

end
end Threading.GroupIn
