import StationaryPH.Threading.Names.Coefficients
import StationaryPH.Threading.Names.EntryMaps

namespace Threading.GroupIn
open Set Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {V : Set ZFSet.{u}} {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- The cosets of an internal subgroup have a system of representatives in the model. -/
private theorem coset_representatives (v : ZFCMinus V) (b : GroupIn V B) (C : AddSubgroup B)
    (hC : subsetCode b.code (C : Set B) ∈ V) :
    ∃ r : B → B, graph b.code (b.code ∘ r) ∈ V ∧ (∀ x, x-r x ∈ C) ∧ ∀ x y, x-y ∈ C → r x = r y := by
  let d := prodCode b.code b.code
  let H := subsetCode b.code (C : Set B)
  let R := subsetCode d {z : B × B | z.1-z.2 ∈ C}
  have hD : ZFSet.range d ∈ V := (range_prodCode _ _).symm ▸ v.prod_mem b.carrier b.carrier
  have dif : Term V d (fun z => b.code (z.1-z.2)) := by
    apply b.sub_term (f := Prod.fst) (g := Prod.snd)
    · simpa only [Function.comp_def,d,prodCode,firstCoord_pair] using (Term.input (W := V) (v := d)).first
    · simpa only [Function.comp_def,d,prodCode,secondCoord_pair] using (Term.input (W := V) (v := d)).second
  have hr : R ∈ V := by
    have h := v.separationReplacement.sep_mem hD dif (Term.param hC)
    simpa only [val_mem_subsetCode b.code.injective] using h
  let E (x : B) := sectionAt R (b.code x)
  have elt (x : B) (z : ZFSet.{u}) : z ∈ E x ↔ ∃ y, b.code y = z ∧ x-y ∈ C := by
    rw [show E x = _ from rfl,mem_sectionAt,mem_subsetCode]
    constructor
    · rintro ⟨⟨p,q⟩,hp,he⟩
      obtain ⟨ep,eq⟩ := ZFSet.pair_inj.mp he
      exact ⟨q,eq,b.code.injective ep ▸ hp⟩
    · rintro ⟨y,rfl,h⟩
      exact ⟨(x,y),h,rfl⟩
  have hE : Term V b.code E := .fiber (.param hr) .input
  have cE : ZFSet.range E ∈ V := v.termImage_mem b.carrier hE
  let D : V := ⟨ZFSet.range E,cE⟩
  let F : Fml (Unit ⊕ (Unit ⊕ Empty)) := isMem (.inr (.inl ())) (.inl ())
  obtain ⟨sel,hs,mem⟩ := v.uniformize F Empty.elim D (fun x hx => by
    obtain ⟨z,hz⟩ := ZFSet.mem_range.mp hx
    refine ⟨⟨b.code z,b.mem v.transitive _⟩,?_⟩
    change b.code z ∈ x.1
    rw [← hz]
    exact (elt _ _).mpr ⟨_,rfl,by rw [sub_self]; exact C.zero_mem⟩)
  let idx (x : B) : D.1.toSet := ⟨E x,(show E x ∈ ZFSet.range E from ZFSet.mem_range.mpr ⟨x,rfl⟩)⟩
  have hsel (x) : (sel (idx x)).1 ∈ E x := mem (idx x)
  choose r eq diff using fun x => (elt x _).mp (hsel x)
  have code (x) : valueAt (graph Subtype.val (fun z => (sel z).1)) (E x) = b.code (r x) :=
    (valueAt_graph Subtype.val_injective (idx x)).trans (eq x).symm
  have tr : Term V b.code (b.code ∘ r) := by
    simpa only [code] using Term.app (.param hs) hE
  refine ⟨r,v.termImage_mem b.carrier (.pair .input tr),diff,fun x y h => b.code.injective ?_⟩
  apply (code x).symm.trans
  rw [show E x = E y from ?_]
  · exact code y
  · ext z
    rw [elt,elt]
    exact exists_congr fun z => and_congr_right fun _ =>
      ⟨fun hx => by simpa using C.sub_mem hx h,fun hy => by simpa using C.add_mem h hy⟩

/-- If a subgroup-valued two-family acquires a trivializer in V, the trivializer
can be chosen in V with values in the subgroup. -/
theorem coset_map (v : ZFCMinus V) (a : GroupIn V A) (b : GroupIn V B)
    (f : A →+ B) (inj : Function.Injective f) (hf : graph a.code (b.code ∘ f) ∈ V) :
    ∃ ρ : B → A, graph b.code (a.code ∘ ρ) ∈ V ∧ ∀ (x y : B) (z : A), f z = x-y → z = ρ x-ρ y := by
  have he : subsetCode b.code (f.range : Set B) = ZFSet.range (b.code ∘ f) := by
    ext z
    rw [mem_subsetCode,ZFSet.mem_range]
    exact ⟨fun ⟨_,⟨i,rfl⟩,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨f i,⟨i,rfl⟩,h⟩⟩
  have hH : subsetCode b.code (f.range : Set B) ∈ V := by
    rw [he,← graphRange_graph a.code]
    exact v.toZFMinus.graphRange_mem hf
  obtain ⟨r,hr,diff,same⟩ := coset_representatives v b f.range hH
  choose ρ hρ using diff
  have re : Term V b.code (b.code ∘ r) := by
    have eq (x : B) : valueAt (graph b.code (b.code ∘ r)) (b.code x) = b.code (r x) := valueAt_graph b.code.injective x
    simpa only [eq] using (Term.app (.param hr) (Term.input (W := V) (v := (b.code : B → ZFSet.{u}))))
  have sub : Term V b.code (fun x => b.code (x-r x)) := b.sub_term (e := (b.code : B → ZFSet.{u})) (f := id) (g := r) (.input) re
  have get (x) : inverseValueAt (graph a.code (b.code ∘ f)) (b.code (x - r x)) = a.code (ρ x) := by
    rw [← hρ x]
    exact inverseValueAt_graph (f := b.code ∘ f) (v := a.code) (b.code.injective.comp inj) (ρ x)
  have tr : Term V b.code (a.code ∘ ρ) := by simpa only [get] using Term.inv (.param hf) sub
  refine ⟨ρ,v.termImage_mem b.carrier (.pair .input tr),fun x y z hz => inj ?_⟩
  have hsame := same x y ⟨z,hz⟩
  rw [hz,map_sub,hρ,hρ,hsame]
  abel

end
end Threading.GroupIn
