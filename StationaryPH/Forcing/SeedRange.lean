import StationaryPH.Forcing.Seed

namespace Forcing
open Set Cardinal Extraction Extraction.InternalSets
universe u v
noncomputable section
variable {κ : Cardinal.{u}} {W : Set ZFSet.{u}} {L : Type v}
variable {Q : Type u} [Preorder Q] [OrderTop Q] (S : SeedSystem κ W L Q)

namespace SeedSystem

/-- The set of positive indices is the projection of the atomic forcing relation. -/
theorem null_indices_of_atomic_relation {N : Set ZFSet.{u}} (hN : SeparationReplacement N)
    (hs : SameSubsets (vertex κ) W N) (w : Q → ZFSet.{u})
    (f : κ.ord.toType → subsets S.ops S.carrier_mem) (η : κ.ord.toType → Name Q)
    (hvalue : ∀ x, memValue (check (kappaSet κ)) (η x) = S.seedValue (f x))
    (hrel : subsetCode (prodCode (vertex κ) w)
      {s | Name.ForcesMem (check (kappaSet κ)) (η s.1) s.2} ∈ N) :
    subsetCode (vertex κ) {x | f x ∈ S.ideal} ∈ W := by
  let R := {s : κ.ord.toType × Q | Name.ForcesMem (check (kappaSet κ)) (η s.1) s.2}
  have him := hN.image_mem (show ZFSet.range (fun s : R => prodCode (vertex κ) w s) ∈ N from hrel)
    (Term.first .input)
  let D := {x | ∃ p : Q, Name.ForcesMem (check (kappaSet κ)) (η x) p}
  have he : subsetCode (vertex κ) D = ZFSet.range (fun s : R => firstCoord (prodCode (vertex κ) w s)) := by
    apply ZFSet.ext; intro z
    simp only [mem_subsetCode,ZFSet.mem_range,prodCode,firstCoord_pair]
    exact ⟨fun ⟨x,⟨p,h⟩,he⟩ => ⟨⟨(x,p),h⟩,he⟩,
      fun ⟨s,he⟩ => ⟨s.1.1,⟨s.1.2,s.2⟩,he⟩⟩
  have hDW : subsetCode (vertex κ) D ∈ W := (hs D).2 (he.symm ▸ him)
  have hi : {x | f x ∈ S.ideal} = Set.univ \ D := by
    ext x
    change S.seedValue (f x) = ⊥ ↔ True ∧ ¬ ∃ p, Name.ForcesMem (check (kappaSet κ)) (η x) p
    rw [← hvalue,RegularOpen.eq_bot_iff]
    simp only [mem_memValue,true_and,not_exists]
  rw [hi,subsetCode_diff ordinalValue_injective]
  exact S.ops.diff_mem S.carrier_mem hDW

/-- Lemma 5.3(2) from the internal sequence of lifted names, the definability
of atomic forcing for internal families in N[G], and agreement on subsets of κ. -/
theorem null_indices {N : Set ZFSet.{u}} (hN : SeparationReplacement N)
    (hs : SameSubsets (vertex κ) W N) (w : Q → ZFSet.{u})
    (hdef : ∀ η : κ.ord.toType → Name Q, graph (vertex κ) (fun x => (η x).code w) ∈ N →
      subsetCode (prodCode (vertex κ) w) {s | Name.ForcesMem (check (kappaSet κ)) (η s.1) s.2} ∈ N)
    (hlift : ∀ f : κ.ord.toType → subsets S.ops S.carrier_mem,
      graph (vertex κ) (fun x => subsetCode (vertex κ) (f x).1) ∈ W →
      ∃ η : κ.ord.toType → Name Q, graph (vertex κ) (fun x => (η x).code w) ∈ N ∧
        (∀ x, η x ∈ S.family) ∧ ∀ l x, (η x).val (S.generics.filter l) = (S.name (f x)).val (S.generics.filter l))
    (f : κ.ord.toType → subsets S.ops S.carrier_mem)
    (hf : graph (vertex κ) (fun x => subsetCode (vertex κ) (f x).1) ∈ W) :
    subsetCode (vertex κ) {x | f x ∈ S.ideal} ∈ W := by
  obtain ⟨η,hη,hT,hval⟩ := hlift f hf
  exact S.null_indices_of_atomic_relation hN hs w f η
    (fun x => S.generics.memValue_eq_of_val S.hereditary S.generic S.check_mem (hT x) (S.name_mem _)
      (fun l => hval l x)) (hdef η hη)

/-- The name consisting of the pairs (check α,f α), as in Lemma 5.3(3). -/
def preimageTags {P : Type u} (f : κ.ord.toType → P) : SubsetName P κ.ord.toType :=
  {a | f a.1 = a.2}

theorem eval_preimageTags {P : Type u} [Top P] (f : κ.ord.toType → P) (G : Set P) (ht : ⊤ ∈ G) :
    ((preimageTags f).toName (vertex κ)).val G = subsetCode (vertex κ) {x | f x ∈ G} := by
  rw [SubsetName.val_eq _ ht]
  congr 1; ext x
  change (∃ p ∈ G, (x,p) ∈ preimageTags f) ↔ f x ∈ G
  exact ⟨fun ⟨p,hp,he⟩ => (show f x = p from he).symm ▸ hp,
    fun h => ⟨f x,h,rfl⟩⟩

/-- Each tail condition is in the range of the seed map. The representatives f
and the factorization of the lifted generic are the inputs from the ultrapower
and the product forcing respectively. -/
theorem principal_in_range {P R : Type u} [Preorder P] [OrderTop P] [Preorder R]
    (vP : P → ZFSet.{u}) (hP : Function.Injective vP)
    (vR : R → ZFSet.{u}) (hR : Function.Injective vR) (π : R ≃o P × Q)
    (G : Set P) (ht : ⊤ ∈ G) (hG : subsetCode vP G ∈ W) (hsep : Separative Q)
    (hliftG : ∀ l, (S.lifts l).map (subsetCode vP G) =
      subsetCode vR {r | (π r).1 ∈ G ∧ (π r).2 ∈ S.generics.filter l})
    (represent : ∀ q : Q, ∃ f : κ.ord.toType → P, graph (vertex κ) (vP ∘ f) ∈ W ∧
      ∀ l, valueAt ((S.lifts l).map (graph (vertex κ) (vP ∘ f))) (kappaSet κ) = vR (π.symm (⊤,q))) :
    ∀ q : Q, ∃ a : subsets S.ops S.carrier_mem, S.seedValue a = iota q := by
  intro q
  obtain ⟨f,hf,hval⟩ := represent q
  let Γ := graph (vertex κ) (vP ∘ f)
  let X := {x | f x ∈ G}
  have hX : subsetCode (vertex κ) X ∈ W := by
    have hbase : ZFSet.range (vertex κ) ∈ W := (range_eq_subsetCode _).symm ▸ S.carrier_mem
    simpa only [valueAt_graph ordinalValue_injective,Function.comp_apply,val_mem_subsetCode hP] using
      S.ops.sep_mem hbase (Term.app (.param hf) .input) (.param hG)
  let a : subsets S.ops S.carrier_mem := ⟨X,hX⟩
  have he : subsetCode (vertex κ) X = preimageAlong (kappaSet κ) Γ (subsetCode vP G) := by
    apply ZFSet.ext; intro z
    rw [mem_subsetCode,mem_preimageAlong]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨mem_subsetCode.2 ⟨x,trivial,rfl⟩, by
        rw [show valueAt Γ (vertex κ x) = _ from valueAt_graph ordinalValue_injective x]
        exact (val_mem_subsetCode hP).2 hx⟩
    · rintro ⟨hz,h⟩
      obtain ⟨x,_,rfl⟩ := mem_subsetCode.1 hz
      rw [show valueAt Γ (vertex κ x) = _ from valueAt_graph ordinalValue_injective x] at h
      exact ⟨x,(val_mem_subsetCode hP).1 h,rfl⟩
  refine ⟨a,(S.generics.eq_iff _ _).2 fun l => ?_⟩
  rw [S.hits_value]
  change kappaSet κ ∈ (S.lifts l).map (subsetCode (vertex κ) X) ↔ _
  rw [he,(S.lifts l).preimage S.carrier_mem hf hG,mem_preimageAlong,hval,hliftG,val_mem_subsetCode hR]
  simp only [mem_setOf_eq,π.apply_symm_apply, ht, (S.lifts l).moved,true_and]
  exact ⟨fun h => ⟨q,h,(iota_le_iff _ _).1 le_rfl⟩,fun ⟨p,hp,hpq⟩ =>
    S.generics.up l ((iota_le_iota_iff hsep p q).1 ((iota_le_iff p _).2 hpq)) hp⟩

end SeedSystem
end
end Forcing
