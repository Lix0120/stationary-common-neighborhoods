import StationaryPH.Square.TransitiveLimit

namespace Square.ElementaryLimit
open FirstOrder FirstOrder.Language Forcing Set Extraction.InternalSets
open Constructible (ordinal mem_ordinal)
universe u
variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
variable {M : I → Type u} [∀ i, setLanguage.Structure (M i)]
variable (f : ∀ i j, i ≤ j → M i ↪ₑ[setLanguage] M j)
local notation "F" => embeddings f
variable [DirectedSystem M (fun i j h => embeddings f i j h)]
local notation "D" => Language.DirectLimit M F
local notation "incl" => DirectLimit.of setLanguage I M F
noncomputable section

/-- The distinguished ordinals θ_i of a directed system. The maps fix each γ < θ_i
and map θ_i to θ_j. -/
structure Ordinals (θ : I → Ordinal.{u}) where
  mono : Monotone θ
  top : ∀ i, M i
  val : ∀ i, Iio (θ i) → M i
  mem_top : ∀ i x, mem x (top i) ↔ ∃ β, val i β = x
  mem_val : ∀ i β x, mem x (val i β) ↔ ∃ γ, γ < β ∧ val i γ = x
  map_top : ∀ i j (h : i ≤ j), f i j h (top i) = top j
  map_val : ∀ i j (h : i ≤ j) β, f i j h (val i β) = val j ⟨β.1,β.2.trans_le (mono h)⟩

private theorem mem_common {i j k : I} (h : i ≤ k) (g : j ≤ k) (x : M i) (y : M j) :
    mem (incl i x) (incl j y) ↔ mem (f i k h x) (f j k g y) := by
  rw [← DirectLimit.of_f (f := F) (hij := h) (x := x),
    ← DirectLimit.of_f (f := F) (hij := g) (x := y)]
  exact map_mem _ _ _

variable {θ : I → Ordinal.{u}} (o : Ordinals f θ)
variable (wf : WellFounded (mem (X := Language.DirectLimit M (embeddings f))))

/-- The image of an ordinal below the distinguished ordinal of a stage is itself. -/
theorem collapse_val (β : Ordinal.{u}) (i : I) (hi : β < θ i) :
    collapse mem wf (incl i (o.val i ⟨β,hi⟩)) = ordinal β := by
  induction β using WellFoundedLT.induction generalizing i with
  | ind β ih =>
    apply ZFSet.ext
    intro z
    rw [mem_collapse,mem_ordinal]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨j,x,rfl⟩ := DirectLimit.exists_of y
      obtain ⟨k,hj,hi'⟩ := directed_of (· ≤ ·) j i
      have h := (mem_common f hj hi' x _).1 hy
      rw [o.map_val] at h
      obtain ⟨γ,hγ,he⟩ := (o.mem_val k _ _).1 h
      refine ⟨γ.1,hγ,?_⟩
      rw [← ih γ.1 hγ k γ.2,he]
      exact congrArg (collapse mem wf) (DirectLimit.of_f (f := F) (hij := hj))
    · rintro ⟨γ,hγ,rfl⟩
      let a : Iio (θ i) := ⟨γ,hγ.trans hi⟩
      refine ⟨incl i (o.val i a),?_,ih γ hγ i a.2⟩
      exact (map_mem (incl i) _ _).2 ((o.mem_val i _ _).2 ⟨a,hγ,rfl⟩)

/-- The image of θ_i in the transitive collapse is sup_j θ_j. -/
theorem collapse_top (i : I) : collapse mem wf (incl i (o.top i)) = ordinal (⨆ j, θ j) := by
  apply ZFSet.ext
  intro z
  rw [mem_collapse,mem_ordinal]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨j,x,rfl⟩ := DirectLimit.exists_of y
    obtain ⟨k,hj,hi⟩ := directed_of (· ≤ ·) j i
    have h := (mem_common f hj hi x _).1 hy
    rw [o.map_top] at h
    obtain ⟨γ,he⟩ := (o.mem_top k _).1 h
    refine ⟨γ.1,γ.2.trans_le (Ordinal.le_iSup θ k),?_⟩
    rw [← collapse_val f o wf γ.1 k γ.2,he]
    exact congrArg (collapse mem wf) (DirectLimit.of_f (f := F) (hij := hj))
  · rintro ⟨γ,hγ,rfl⟩
    obtain ⟨j,hj⟩ := Ordinal.lt_iSup_iff.1 hγ
    obtain ⟨k,hjk,hik⟩ := directed_of (· ≤ ·) j i
    let a : Iio (θ k) := ⟨γ,hj.trans_le (o.mono hjk)⟩
    refine ⟨incl k (o.val k a),?_,collapse_val f o wf γ k a.2⟩
    rw [← DirectLimit.of_f (f := F) (hij := hik) (x := o.top i)]
    apply (map_mem (incl k) _ _).2
    rw [show (F i k hik) (o.top i) = o.top k from o.map_top i k hik]
    exact (o.mem_top k _).2 ⟨a,rfl⟩

/-- The image of B∩θ_i in the transitive collapse is the same B⊆sup_i θ_i. -/
theorem collapse_inter (B : Set (Ordinal.{u})) (bounded : ∀ β ∈ B, β < ⨆ i, θ i)
    (b : ∀ i, M i) (hb : ∀ i x, mem x (b i) ↔ ∃ γ, γ.1 ∈ B ∧ o.val i γ = x)
    (coh : ∀ i j (h : i ≤ j), f i j h (b i) = b j) (i : I) :
    collapse mem wf (incl i (b i)) = (ordinal (⨆ j, θ j)).sep (fun z => z.rank ∈ B) := by
  apply ZFSet.ext
  intro z
  rw [mem_collapse,ZFSet.mem_sep,mem_ordinal]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨j,x,rfl⟩ := DirectLimit.exists_of y
    obtain ⟨k,hj,hi⟩ := directed_of (· ≤ ·) j i
    have h := (mem_common f hj hi x _).1 hy
    rw [coh] at h
    obtain ⟨γ,hγ,he⟩ := (hb k _).1 h
    have H : ordinal γ.1 = collapse mem wf (incl j x) := by
      rw [← collapse_val f o wf γ.1 k γ.2,he]
      exact congrArg (collapse mem wf) (DirectLimit.of_f (f := F) (hij := hj))
    exact ⟨⟨γ.1,bounded γ.1 hγ,H⟩,by simpa only [← H,Constructible.rank_ordinal] using hγ⟩
  · rintro ⟨⟨γ,hγ,rfl⟩,hbγ⟩
    rw [Constructible.rank_ordinal] at hbγ
    obtain ⟨j,hj⟩ := Ordinal.lt_iSup_iff.1 hγ
    obtain ⟨k,hjk,hik⟩ := directed_of (· ≤ ·) j i
    let a : Iio (θ k) := ⟨γ,hj.trans_le (o.mono hjk)⟩
    refine ⟨incl k (o.val k a),?_,collapse_val f o wf γ k a.2⟩
    rw [← DirectLimit.of_f (f := F) (hij := hik) (x := b i)]
    apply (map_mem (incl k) _ _).2
    rw [show (F i k hik) (b i) = b k from coh i k hik]
    exact (hb k _).2 ⟨a,hbγ,rfl⟩

end
end Square.ElementaryLimit
