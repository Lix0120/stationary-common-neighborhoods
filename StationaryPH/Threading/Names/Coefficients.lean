import StationaryPH.Threading.Names.Generic
import StationaryPH.Forcing.ExtensionChoice
import StationaryPH.Forcing.InternalWellFounded

namespace Threading
open Set Forcing Forcing.SetFormula Extraction.InternalSets Cardinal
universe u
noncomputable section

/-- A group in a transitive model, coded by its underlying set and its subtraction graph. -/
structure GroupIn (V : Set ZFSet.{u}) (A : Type u) [AddCommGroup A] where
  code : A ↪ ZFSet.{u}
  carrier : ZFSet.range code ∈ V
  sub : graph (prodCode code code) (fun x => code (x.1 - x.2)) ∈ V

namespace GroupIn
variable {V : Set ZFSet.{u}} {A B J : Type u} [AddCommGroup A] [AddCommGroup B]

theorem mem (a : GroupIn V A) (v : Transitive V) (x : A) : a.code x ∈ V :=
  v a.carrier (ZFSet.mem_range.mpr ⟨x,rfl⟩)

def subtraction (a : GroupIn V A) := graph (prodCode a.code a.code) (fun x => a.code (x.1 - x.2))

theorem sub_apply (a : GroupIn V A) (x y : A) : valueAt a.subtraction (ZFSet.pair (a.code x) (a.code y)) = a.code (x-y) :=
  valueAt_graph (prodCode_injective a.code.injective a.code.injective) (x,y)

theorem sub_term (a : GroupIn V A) {e : J → ZFSet.{u}} {f g : J → A} (hf : Term V e (a.code ∘ f)) (hg : Term V e (a.code ∘ g)) :
    Term V e (fun z => a.code (f z - g z)) := by
  simpa only [Function.comp_apply,sub_apply] using Term.app (.param (show a.subtraction ∈ V from a.sub)) (Term.pair hf hg)

private theorem multiples (v : ZFCMinus V) (a : GroupIn V A) (b : GroupIn V B) (x : A) (y : B) :
    ZFSet.range (fun n : ℕ => ZFSet.pair (a.code (n • x)) (b.code (n • y))) ∈ V := by
  let d := prodCode a.code b.code
  let step (z : A × B) := ZFSet.pair (a.code (z.1 - -x)) (b.code (z.2 - -y))
  have hD : ZFSet.range d ∈ V := (range_prodCode _ _).symm ▸ v.prod_mem a.carrier b.carrier
  have stepTerm : Term V d step := by
    apply Term.pair
    · apply a.sub_term (f := Prod.fst) (g := fun _ => -x)
      · simpa only [Function.comp_def,d,prodCode,firstCoord_pair] using (Term.input (W := V) (v := d)).first
      · exact .param (a.mem v.transitive _)
    · apply b.sub_term (f := Prod.snd) (g := fun _ => -y)
      · simpa only [Function.comp_def,d,prodCode,secondCoord_pair] using (Term.input (W := V) (v := d)).second
      · exact .param (b.mem v.transitive _)
  let F := graph d step
  have hF : F ∈ V := v.termImage_mem hD (.pair .input stepTerm)
  let f (n : ℕ) := ZFSet.pair (a.code (n • x)) (b.code (n • y))
  have h0 : f 0 ∈ V := v.pairCode_mem (a.mem v.transitive _) (b.mem v.transitive _)
  have h := v.iteration_mem ⟨f 0,h0⟩ ⟨F,hF⟩ f rfl (fun n => by
    rw [show valueAt F (f n) = step (n • x,n • y) from valueAt_graph (f := step) (v := d) (prodCode_injective a.code.injective b.code.injective) (n • x,n • y)]
    simp [f,step,succ_nsmul])
  simpa only [graphRange_graph] using v.toZFMinus.graphRange_mem h

/-- Every homomorphism from a cyclic group in V to an abelian group in V has its graph in V. -/
theorem cyclic_hom_mem (v : ZFCMinus V) (a : GroupIn V A) (b : GroupIn V B) (f : A →+ B)
    (g : A) (gen : ∀ x : A, ∃ k : ℤ, k • g = x) : graph a.code (b.code ∘ f) ∈ V := by
  let H (g : A) := ZFSet.range (fun n : ℕ => ZFSet.pair (a.code (n • g)) (b.code (n • f g)))
  have both : H g ∪ H (-g) ∈ V := ZFSet.sUnion_pair ▸ v.union_mem (v.pair_mem (multiples v a b g (f g)) (multiples v a b (-g) (f (-g))))
  have eq : H g ∪ H (-g) = graph a.code (b.code ∘ f) := by
    ext t
    rw [ZFSet.mem_union]
    constructor
    · rintro (h|h)
      all_goals obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp h
      · exact ZFSet.mem_range.mpr ⟨n • g,by simp [Function.comp_def]⟩
      · exact ZFSet.mem_range.mpr ⟨n • -g,by simp [Function.comp_def]⟩
    · intro h
      obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp h
      obtain ⟨k,rfl⟩ := gen x
      cases k with
      | ofNat n => exact Or.inl (ZFSet.mem_range.mpr ⟨n,by simp [Function.comp_def]⟩)
      | negSucc n => exact Or.inr (ZFSet.mem_range.mpr ⟨n+1,by simp [Function.comp_def,negSucc_zsmul]⟩)
  exact eq ▸ both

end GroupIn
end
end Threading
