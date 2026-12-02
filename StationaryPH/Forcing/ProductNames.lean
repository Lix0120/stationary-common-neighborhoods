import StationaryPH.Forcing.GenericLift

namespace Forcing
open Set Extraction.InternalSets
universe u
noncomputable section
variable {P Q R : Type u}

namespace Name

/-- The Q-name obtained from an R-name along R ≅ P × Q after fixing G. -/
def sectionName (π : R → P × Q) (G : Set P) : Name R → Name Q
  | .mk I c r => .mk {i : I // (π (r i)).1 ∈ G} (fun i => sectionName π G (c i.1)) (fun i => (π (r i.1)).2)

theorem val_sectionName (π : R → P × Q) (G : Set P) (H : Set Q) (σ : Name R) :
    (σ.sectionName π G).val H = σ.val {r | (π r).1 ∈ G ∧ (π r).2 ∈ H} := by
  induction σ with
  | mk I c r ih =>
    apply ZFSet.ext; intro z
    simp only [sectionName,val,ZFSet.mem_range,ih]
    exact ⟨fun ⟨⟨⟨i,hi⟩,hj⟩,he⟩ => ⟨⟨i,hi,hj⟩,he⟩,
      fun ⟨⟨i,hi,hj⟩,he⟩ => ⟨⟨⟨i,hi⟩,hj⟩,he⟩⟩

/-- The name for an unordered pair. -/
def unorderedPair [Top P] (a b : Name P) : Name P :=
  .mk (ULift.{u} Bool) (fun i => if i.down then b else a) (fun _ => ⊤)

theorem val_unorderedPair [Top P] (a b : Name P) {G : Set P} (hg : ⊤ ∈ G) :
    (unorderedPair a b).val G = ({a.val G,b.val G} : ZFSet) := by
  apply ZFSet.ext; intro z
  rw [unorderedPair,val,ZFSet.mem_range,ZFSet.mem_pair]
  constructor
  · rintro ⟨⟨⟨i⟩,_⟩,rfl⟩; cases i <;> simp
  · rintro (rfl|rfl)
    · exact ⟨⟨⟨false⟩,hg⟩,rfl⟩
    · exact ⟨⟨⟨true⟩,hg⟩,rfl⟩

def orderedPair [Top P] (a b : Name P) : Name P := unorderedPair (unorderedPair a a) (unorderedPair a b)

theorem val_orderedPair [Top P] (a b : Name P) {G : Set P} (hg : ⊤ ∈ G) :
    (orderedPair a b).val G = ZFSet.pair (a.val G) (b.val G) := by
  simp only [orderedPair,val_unorderedPair _ _ hg,ZFSet.pair_eq_singleton]; rfl

/-- A P-name for the ordinary code of the Q-name σ_G. -/
def sectionCodeName [Top P] (π : R → P × Q) (w : Q → ZFSet.{u}) : Name R → Name P
  | .mk I c r => .mk I (fun i => orderedPair (sectionCodeName π w (c i)) (check (w (π (r i)).2)))
      (fun i => (π (r i)).1)

theorem val_sectionCodeName [Top P] (π : R → P × Q) (w : Q → ZFSet.{u}) (G : Set P) (hg : ⊤ ∈ G) (σ : Name R) :
    (σ.sectionCodeName π w).val G = (σ.sectionName π G).code w := by
  induction σ with
  | mk I c r ih =>
    simp only [sectionCodeName,val,sectionName,code,val_orderedPair _ _ hg,val_check hg,ih]

theorem sectionCode_mem_extension [Top P] (π : R → P × Q) (w : Q → ZFSet.{u})
    (v : P → ZFSet.{u}) (G : Set P) (hg : ⊤ ∈ G) {M : Set ZFSet.{u}} (σ : Name R)
    (h : (σ.sectionCodeName π w).code v ∈ M) : (σ.sectionName π G).code w ∈ extension M v G :=
  ⟨σ.sectionCodeName π w,h,val_sectionCodeName π w G hg σ⟩

end Name
end
end Forcing
