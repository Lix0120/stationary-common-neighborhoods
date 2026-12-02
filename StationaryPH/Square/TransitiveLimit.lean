import StationaryPH.Square.ElementaryLimit
import StationaryPH.Square.Constructible

namespace Square.ElementaryLimit
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Forcing Set Extraction.InternalSets
universe u
variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
variable {M : I → Type u} [∀ i, setLanguage.Structure (M i)]
variable (f : ∀ i j, i ≤ j → M i ↪ₑ[setLanguage] M j)
local notation "F" => embeddings f
variable [DirectedSystem M (fun i j h => embeddings f i j h)]
local notation "D" => Language.DirectLimit M F
local notation "incl" => DirectLimit.of setLanguage I M F

noncomputable section

abbrev mem {X : Type u} [setLanguage.Structure X] (x y : X) : Prop := RelMap (L := setLanguage) MembershipSymbol.mem ![x,y]

theorem map_mem {X Y : Type u} [setLanguage.Structure X] [setLanguage.Structure Y]
    (g : X ↪[setLanguage] Y) (x y : X) : mem (g x) (g y) ↔ mem x y := by
  have he : g ∘ ![x,y] = ![g x,g y] := by funext n; fin_cases n <;> rfl
  simpa only [mem,← he] using g.map_rel MembershipSymbol.mem ![x,y]

/-- If each stage has extensional membership, the direct limit is extensional. -/
theorem extensional (ext : ∀ i, ∀ x y : M i, (∀ z, mem z x ↔ mem z y) → x = y)
    (x y : D) (h : ∀ z, mem z x ↔ mem z y) : x = y := by
  obtain ⟨i,x,rfl⟩ := DirectLimit.exists_of x
  obtain ⟨j,y,rfl⟩ := DirectLimit.exists_of y
  obtain ⟨k,hik,hjk⟩ := directed_of (· ≤ ·) i j
  rw [← DirectLimit.of_f (f := F) (x := x) (hij := hik),← DirectLimit.of_f (f := F) (x := y) (hij := hjk)] at h ⊢
  exact congrArg (incl k) (ext k _ _ fun z =>
    (map_mem (incl k) z _).symm.trans ((h _).trans (map_mem (incl k) z _)))

theorem collapse_inj {X : Type u} {r : X → X → Prop} (wf : WellFounded r)
    (ext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y) : Function.Injective (collapse r wf) := by
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro y eq
    apply ext x y
    intro z
    constructor
    · intro hz
      have h : collapse r wf z ∈ collapse r wf y := eq ▸ (mem_collapse wf _ _).2 ⟨z,hz,rfl⟩
      obtain ⟨v,hv,he⟩ := (mem_collapse wf _ _).1 h
      exact ih z hz he.symm ▸ hv
    · intro hz
      have h : collapse r wf z ∈ collapse r wf x := eq.symm ▸ (mem_collapse wf _ _).2 ⟨z,hz,rfl⟩
      obtain ⟨v,hv,he⟩ := (mem_collapse wf _ _).1 h
      exact ih v hv he ▸ hv

/-- The transitive collapse of the directed system. -/
def model (wf : WellFounded (mem (X := D))) : ZFSet.{u} := ZFSet.range (collapse mem wf)

theorem model_transitive (wf : WellFounded (mem (X := D))) : (model f wf).IsTransitive := by
  intro t ht z hz
  obtain ⟨y,rfl⟩ := ZFSet.mem_range.1 ht
  obtain ⟨x,_,rfl⟩ := (mem_collapse wf _ _).1 hz
  exact ZFSet.mem_range.2 ⟨x,rfl⟩

def collapseEquiv (wf : WellFounded (mem (X := D)))
    (ext : ∀ i, ∀ x y : M i, (∀ z, mem z x ↔ mem z y) → x = y) :
    D ≃[setLanguage] (model f wf).toSet where
  toEquiv := Equiv.ofBijective (fun x : D => (⟨collapse mem wf x,ZFSet.mem_range.2 ⟨x,rfl⟩⟩ : (model f wf).toSet))
    ⟨fun _ _ h => collapse_inj wf (extensional f ext) (congrArg Subtype.val h),
      fun t => by obtain ⟨x,hx⟩ := ZFSet.mem_range.1 t.2; exact ⟨x,Subtype.ext hx⟩⟩
  map_fun' := fun {_} g => nomatch g
  map_rel' := fun {_} R => by
    cases R
    intro s
    change collapse mem wf (s 0) ∈ collapse mem wf (s 1) ↔ RelMap (L := setLanguage) MembershipSymbol.mem s
    have eq : ![s 0,s 1] = s := by funext n; fin_cases n <;> rfl
    rw [mem_collapse]
    exact ⟨fun ⟨y,hy,he⟩ => by
      have h := collapse_inj wf (extensional f ext) he ▸ hy
      change RelMap (L := setLanguage) MembershipSymbol.mem ![s 0,s 1] at h
      rwa [eq] at h,fun h => ⟨s 0,by simpa only [mem,eq] using h,rfl⟩⟩

/-- The compatible elementary embeddings into a transitive set after Mostowski collapse. -/
theorem transitive_model (upper : ∀ s : ℕ → I, ∃ i, ∀ n, s n ≤ i)
    (wf : ∀ i, WellFounded (mem (X := M i)))
    (ext : ∀ i, ∀ x y : M i, (∀ z, mem z x ↔ mem z y) → x = y) :
    ∃ t : ZFSet.{u}, t.IsTransitive ∧ ∃ j : ∀ i, M i ↪ₑ[setLanguage] t.toSet,
      (∀ i k (hik : i ≤ k) x, j k (f i k hik x) = j i x) ∧ ∀ z, ∃ i x, j i x = z := by
  let w := wellFounded f upper MembershipSymbol.mem wf
  let e := collapseEquiv f w ext
  refine ⟨model f w,model_transitive f w,fun i => e.toElementaryEmbedding.comp (of f i),?_,?_⟩
  · intro i k hik x
    exact congrArg e (DirectLimit.of_f (f := F) (hij := hik))
  · intro z
    obtain ⟨x,rfl⟩ := e.surjective z
    obtain ⟨i,y,rfl⟩ := DirectLimit.exists_of x
    exact ⟨i,y,rfl⟩

end
end Square.ElementaryLimit
