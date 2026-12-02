import StationaryPH.Threading.Names.Generic

namespace Threading
open Set Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {K A B : Type u} [LinearOrder K]

abbrev TwoCoord (K : Type u) [LinearOrder K] := (i : RowPair K) × Iio i.1.1
abbrev Position (K : Type u) [LinearOrder K] := OneCoord K ⊕ TwoCoord K

def splitEntry : (OneEntry K A ⊕ TwoEntry K A) ≃ Position K × A where
  toFun
    | .inl ⟨a,x,c⟩ => (.inl ⟨a,x⟩,c)
    | .inr ⟨a,b,h,x,c⟩ => (.inr ⟨⟨(a,b),h⟩,x⟩,c)
  invFun
    | (.inl ⟨a,x⟩,c) => .inl ⟨a,x,c⟩
    | (.inr ⟨⟨(a,b),h⟩,x⟩,c) => .inr ⟨a,b,h,x,c⟩
  left_inv z := by rcases z with ⟨a,x,c⟩|⟨a,b,h,x,c⟩ <;> rfl
  right_inv z := by rcases z with ⟨⟨a,x⟩|⟨⟨⟨a,b⟩,h⟩,x⟩,c⟩ <;> rfl

def positionCode (j : Position K ↪ ZFSet.{u}) (c : A ↪ ZFSet.{u}) : EntryCode K A :=
  splitEntry.toEmbedding.trans ⟨prodCode j c,prodCode_injective j.injective c.injective⟩

theorem graphOne_eq (j : Position K ↪ ZFSet.{u}) (c : A ↪ ZFSet.{u}) (ψ : One (univ : Set K) A) :
    subsetCode (positionCode j c).one (oneGraph ψ) =
      graph (fun t : OneCoord K => j (.inl t)) (fun t => c (ψ ⟨t.1,trivial⟩ t.2)) := by
  ext z
  rw [mem_subsetCode,graph,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨a,x,b⟩,hb,rfl⟩
    exact ⟨⟨a,x⟩,congrArg (fun b => ZFSet.pair (j (.inl ⟨a,x⟩)) (c b)) hb⟩
  · rintro ⟨t,rfl⟩
    exact ⟨⟨t.1,t.2,ψ ⟨t.1,trivial⟩ t.2⟩,rfl,rfl⟩

theorem graphTwo_eq (j : Position K ↪ ZFSet.{u}) (c : A ↪ ZFSet.{u}) (Φ : Total K A) :
    subsetCode (positionCode j c).two (twoGraph Φ) =
      graph (fun t : TwoCoord K => j (.inr t)) (fun t => c (Φ ⟨t.1.1.1,trivial⟩ ⟨t.1.1.2,trivial⟩ t.1.2 t.2)) := by
  ext z
  rw [mem_subsetCode,graph,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨a,b,h,x,e⟩,he,rfl⟩
    let t : TwoCoord K := ⟨⟨(a,b),h⟩,x⟩
    exact ⟨t,congrArg (fun c' => ZFSet.pair (j (.inr t)) (c c')) he⟩
  · rintro ⟨t,rfl⟩
    exact ⟨⟨t.1.1.1,t.1.1.2,t.1.2,t.2,Φ ⟨t.1.1.1,trivial⟩ ⟨t.1.1.2,trivial⟩ t.1.2 t.2⟩,rfl,rfl⟩

theorem graph_comp_mem {V : Set ZFSet.{u}} (v : ZFCMinus V) {J : Type u} {idx : J → ZFSet.{u}}
    {a : A ↪ ZFSet.{u}} {b : B ↪ ZFSet.{u}} {s : J → A} {f : A → B}
    (src : graph idx (a ∘ s) ∈ V) (hf : graph a (b ∘ f) ∈ V) : graph idx (b ∘ f ∘ s) ∈ V := by
  let e (j : J) := ZFSet.pair (idx j) (a (s j))
  have fst : Term V e idx := by simpa only [e,firstCoord_pair] using (Term.input (W := V) (v := e)).first
  have snd : Term V e (a ∘ s) := by simpa only [e,secondCoord_pair,Function.comp_def] using (Term.input (W := V) (v := e)).second
  have app := Term.app (.param hf) snd
  have eq (j) : valueAt (graph a (b ∘ f)) (a (s j)) = b (f (s j)) := valueAt_graph a.injective _
  exact v.termImage_mem src (.pair fst (by simpa only [Function.comp_apply,eq] using app))

theorem mapOne_mem {V : Set ZFSet.{u}} (v : ZFCMinus V) (j : Position K ↪ ZFSet.{u})
    {a : A ↪ ZFSet.{u}} {b : B ↪ ZFSet.{u}} (ψ : One (univ : Set K) A) (f : A → B)
    (hs : subsetCode (positionCode j a).one (oneGraph ψ) ∈ V) (hf : graph a (b ∘ f) ∈ V) :
    subsetCode (positionCode j b).one (oneGraph (fun i x => f (ψ i x))) ∈ V := by
  rw [graphOne_eq] at hs ⊢
  exact graph_comp_mem v hs hf

theorem mapTwo_mem {V : Set ZFSet.{u}} (v : ZFCMinus V) (j : Position K ↪ ZFSet.{u})
    {a : A ↪ ZFSet.{u}} {b : B ↪ ZFSet.{u}} (Φ : Total K A) (f : A → B)
    (hs : subsetCode (positionCode j a).two (twoGraph Φ) ∈ V) (hf : graph a (b ∘ f) ∈ V) :
    subsetCode (positionCode j b).two (twoGraph (mapTwo f Φ)) ∈ V := by
  rw [graphTwo_eq] at hs ⊢
  exact graph_comp_mem v hs hf

end
end Threading
