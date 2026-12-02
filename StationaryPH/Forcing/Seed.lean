import StationaryPH.Forcing.BooleanValues
import StationaryPH.LocalModel

namespace Forcing
open Set Cardinal Extraction Extraction.InternalSets
universe u v
noncomputable section

/-- Union of a family with domain d and function graph R. -/
def unionAlong (d R : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sUnion (ZFSet.range fun x : d.toSet => valueAt R x)

@[simp] theorem mem_unionAlong (d R z : ZFSet.{u}) :
    z ∈ unionAlong d R ↔ ∃ x ∈ d, z ∈ valueAt R x := by
  simp [unionAlong, ZFSet.mem_range]

/-- The diagonal union of a family with ordinal domain d and graph R. -/
def diagonalAlong (d R : ZFSet.{u}) : ZFSet.{u} :=
  d.sep fun y => ∃ x ∈ y, y ∈ valueAt R x

@[simp] theorem mem_diagonalAlong (d R z : ZFSet.{u}) :
    z ∈ diagonalAlong d R ↔ z ∈ d ∧ ∃ x ∈ z, z ∈ valueAt R x := ZFSet.mem_sep

/-- Inverse image of a set under the function graph R with domain d. -/
def preimageAlong (d R A : ZFSet.{u}) : ZFSet.{u} :=
  d.sep fun x => valueAt R x ∈ A

@[simp] theorem mem_preimageAlong (d R A z : ZFSet.{u}) :
    z ∈ preimageAlong d R A ↔ z ∈ d ∧ valueAt R z ∈ A := ZFSet.mem_sep

/-- Closure in the ordinal k, written with bounded set quantifiers. -/
def OrdinalClosed (C k : ZFSet.{u}) : Prop :=
  ∀ d ∈ k, d.Nonempty → (∀ a ∈ d, ∃ b ∈ C, b ∈ d ∧ a ∈ b) → d ∈ C

/-- The properties of an elementary lift with critical point κ used in the
seed calculation. The operations and ordinal closure are evaluated on actual ZFC sets. -/
structure CriticalLift {K : Type u} (W : Set ZFSet.{u}) (v : K → ZFSet.{u}) where
  map : ZFSet.{u} → ZFSet.{u}
  fixed : ∀ a, map (v a) = v a
  moved : subsetCode v univ ∈ map (subsetCode v univ)
  mem : ∀ {a b}, a ∈ W → b ∈ W → a ∈ b → map a ∈ map b
  mono : ∀ {a b}, a ∈ W → b ∈ W → a ⊆ b → map a ⊆ map b
  empty : map ∅ = ∅
  union : ∀ {a b}, a ∈ W → b ∈ W → map (a ∪ b) = map a ∪ map b
  inter : ∀ {a b}, a ∈ W → b ∈ W → map (a ∩ b) = map a ∩ map b
  diff : ∀ {a b}, a ∈ W → b ∈ W → map (a \ b) = map a \ map b
  eval : ∀ {a b}, a ∈ W → b ∈ W → map (valueAt a b) = valueAt (map a) (map b)
  unionAlong : ∀ {a b}, a ∈ W → b ∈ W → map (Forcing.unionAlong a b) = Forcing.unionAlong (map a) (map b)
  diagonal : ∀ {a b}, a ∈ W → b ∈ W → map (diagonalAlong a b) = diagonalAlong (map a) (map b)
  preimage : ∀ {a b c}, a ∈ W → b ∈ W → c ∈ W → map (preimageAlong a b c) = preimageAlong (map a) (map b) (map c)
  closed : ∀ {a b}, a ∈ W → b ∈ W → OrdinalClosed a b → OrdinalClosed (map a) (map b)

theorem subsetCode_inter {K : Type u} {v : K → ZFSet.{u}} (hv : Function.Injective v)
    (S T : Set K) : subsetCode v (S ∩ T) = subsetCode v S ∩ subsetCode v T := by
  apply ZFSet.ext
  intro z
  simp only [mem_subsetCode,ZFSet.mem_inter,mem_inter_iff]
  constructor
  · rintro ⟨a,⟨hs,ht⟩,rfl⟩; exact ⟨⟨a,hs,rfl⟩,a,ht,rfl⟩
  · rintro ⟨⟨a,ha,rfl⟩,b,hb,he⟩
    exact ⟨a,⟨ha,hv he ▸ hb⟩,rfl⟩

abbrev vertex (κ : Cardinal.{u}) := ordinalValue (K := κ.ord.toType)
abbrev kappaSet (κ : Cardinal.{u}) := subsetCode (vertex κ) univ

variable {κ : Cardinal.{u}} {W : Set ZFSet.{u}}
variable {Q : Type u} [Preorder Q] [OrderTop Q]

/-- A family of tail-generic filters and lifts, together with the lifted names
for the elements of the algebra. The valuation hypothesis is the lifting identity
for the chosen representatives. -/
structure SeedSystem (κ : Cardinal.{u}) (W : Set ZFSet.{u}) (L : Type v) (Q : Type u) [Preorder Q] [OrderTop Q] where
  ops : SeparationReplacement W
  carrier_mem : kappaSet κ ∈ W
  generics : FilterFamily L Q
  lifts : L → CriticalLift W (vertex κ)
  name : subsets ops carrier_mem → Name Q
  family : Set (Name Q)
  hereditary : HereditaryNames family
  generic : ∀ l, AtomicGeneric family (generics.filter l)
  check_mem : check (kappaSet κ) ∈ family
  name_mem : ∀ a, name a ∈ family
  val_eq : ∀ l a, (name a).val (generics.filter l) = (lifts l).map (subsetCode (vertex κ) a.1)

namespace SeedSystem
variable {L : Type v} (S : SeedSystem κ W L Q)

/-- The Boolean value b_A from Lemma 5.3. -/
def seedValue (a : subsets S.ops S.carrier_mem) : RegularOpen Q := memValue (check (kappaSet κ)) (S.name a)

theorem hits_value (l : L) (a : subsets S.ops S.carrier_mem) :
    S.generics.hits l (S.seedValue a) ↔ kappaSet κ ∈ (S.lifts l).map (subsetCode (vertex κ) a.1) := by
  change (∃ p ∈ S.generics.filter l, Name.ForcesMem (check (kappaSet κ)) (S.name a) p) ↔ _
  rw [← (S.generic l).mem_iff S.hereditary S.check_mem (S.name_mem a), S.val_eq]
  obtain ⟨p,hp⟩ := S.generics.nonempty l
  rw [val_check (S.generics.up l (show p ≤ ⊤ from le_top) hp)]

theorem value_eq_bot (a : subsets S.ops S.carrier_mem) :
    S.seedValue a = ⊥ ↔ ∀ l, kappaSet κ ∉ (S.lifts l).map (subsetCode (vertex κ) a.1) := by
  simp only [S.generics.eq_bot_iff,S.hits_value]

/-- The map A ↦ b_A preserves the Boolean operations. -/
def hom : BoundedLatticeHom (subsets S.ops S.carrier_mem) (RegularOpen Q) where
  toFun := S.seedValue
  map_top' := (S.generics.eq_iff (S.seedValue ⊤) ⊤).2 fun l => by
    rw [S.hits_value]
    exact ⟨fun _ => S.generics.hits_top l,fun _ => (S.lifts l).moved⟩
  map_bot' := (S.value_eq_bot _).2 fun l => by
    change kappaSet κ ∉ (S.lifts l).map (subsetCode (vertex κ) ∅)
    rw [subsetCode_empty,(S.lifts l).empty]
    exact ZFSet.not_mem_empty _
  map_inf' := fun a b => (S.generics.eq_iff (S.seedValue (a ⊓ b)) (S.seedValue a ⊓ S.seedValue b)).2 fun l => by
    rw [S.generics.hits_inf,S.hits_value,S.hits_value,S.hits_value]
    change (_ ∈ (S.lifts l).map (subsetCode (vertex κ) (a.1 ∩ b.1))) ↔ _
    rw [subsetCode_inter ordinalValue_injective,(S.lifts l).inter a.2 b.2,ZFSet.mem_inter]
  map_sup' := by
    intro a b
    have h (l : L) : S.generics.hits l (S.seedValue (a ⊔ b)) ↔
        S.generics.hits l (S.seedValue a) ∨ S.generics.hits l (S.seedValue b) := by
      simp only [S.hits_value]
      change (_ ∈ (S.lifts l).map (subsetCode (vertex κ) (a.1 ∪ b.1))) ↔ _
      rw [subsetCode_union,(S.lifts l).union a.2 b.2,ZFSet.mem_union]
    refine le_antisymm ((S.generics.le_iff _ _).2 fun l hh =>
      ((h l).1 hh).elim (S.generics.hits_mono le_sup_left) (S.generics.hits_mono le_sup_right)) ?_
    exact sup_le ((S.generics.le_iff _ _).2 fun l hh => (h l).2 (Or.inl hh))
      ((S.generics.le_iff _ _).2 fun l hh => (h l).2 (Or.inr hh))

/-- The seed ideal and its quotient embedding. -/
def ideal := BooleanKernel.ideal S.hom

theorem null_iff (a : subsets S.ops S.carrier_mem) :
    a ∈ S.ideal ↔ ∀ l, kappaSet κ ∉ (S.lifts l).map (subsetCode (vertex κ) a.1) := S.value_eq_bot a

instance proper : S.ideal.IsProper := by
  haveI : Nontrivial (RegularOpen Q) := ⟨⟨iota (⊤ : Q),⊥,iota_ne_bot _⟩⟩
  exact BooleanKernel.isProper S.hom

def quotientEmbedding : IdealQuotient.Carrier S.ideal ↪o RegularOpen Q :=
  BooleanKernel.quotientEmbedding S.hom

@[simp] theorem quotientEmbedding_mk (a : subsets S.ops S.carrier_mem) :
    S.quotientEmbedding (IdealQuotient.mk S.ideal a) = S.seedValue a := rfl

private theorem vertex_mem (hW : SeparationReplacement W) (hκ : kappaSet κ ∈ W) (a : κ.ord.toType) : (vertex κ) a ∈ W :=
  hW.transitive hκ (mem_subsetCode.2 ⟨a,trivial,rfl⟩)

theorem bounded_null (a : subsets S.ops S.carrier_mem) (b : κ.ord.toType) (hab : ∀ x ∈ a.1, x < b) : a ∈ S.ideal := by
  apply (S.null_iff a).2
  intro l h
  have he (z : ZFSet.{u}) (hz : z ∈ subsetCode (vertex κ) a.1) : z ∈ (vertex κ) b := by
    obtain ⟨x,hx,rfl⟩ := mem_subsetCode.1 hz
    exact ordinalValue_mem_of_lt (hab x hx)
  have h' := (S.lifts l).mono a.2 (vertex_mem S.ops S.carrier_mem b) (fun z hz => he z hz) h
  rw [(S.lifts l).fixed] at h'
  exact ZFSet.mem_asymm h' (mem_subsetCode.2 ⟨b,trivial,rfl⟩)

/-- The closedness of a ground club as a property of its coded set of ordinals. -/
theorem ordinalClosed_of_isClub {C : Set κ.ord.toType} (hC : IsClub C) :
    OrdinalClosed (subsetCode (vertex κ) C) (kappaSet κ) := by
  rintro z hz hz₀ hzlim
  obtain ⟨d,_,rfl⟩ := mem_subsetCode.1 hz
  apply (val_mem_subsetCode ordinalValue_injective).2
  apply hC.closed d
  · obtain ⟨x,hx⟩ := hz₀
    obtain ⟨a,ha,_⟩ := mem_ordinalValue_iff.1 hx
    exact ⟨a,ha⟩
  · intro a ha
    obtain ⟨y,hy,hyd,hay⟩ := hzlim ((vertex κ) a) (ordinalValue_mem_of_lt ha)
    obtain ⟨b,hb,rfl⟩ := mem_subsetCode.1 hy
    exact ⟨b,hb,ordinalValue_mem.1 hay,ordinalValue_mem.1 hyd⟩

theorem club_compl_null (a : subsets S.ops S.carrier_mem) (hC : IsClub a.1) (hne : Nonempty κ.ord.toType) : aᶜ ∈ S.ideal := by
  apply (S.null_iff _).2
  intro l h
  let j := S.lifts l
  have hcompl : subsetCode (vertex κ) (a.1)ᶜ = kappaSet κ \ subsetCode (vertex κ) a.1 := by
    rw [← subsetCode_diff ordinalValue_injective]
    congr 1; ext; simp
  change _ ∈ j.map (subsetCode (vertex κ) a.1ᶜ) at h
  rw [hcompl,j.diff S.carrier_mem a.2,ZFSet.mem_diff] at h
  apply h.2
  apply j.closed a.2 S.carrier_mem (ordinalClosed_of_isClub hC) _ j.moved
  · exact ⟨_,mem_subsetCode.2 ⟨hne.some,trivial,rfl⟩⟩
  · intro z hz
    obtain ⟨b,_,rfl⟩ := mem_subsetCode.1 hz
    obtain ⟨d,hd,hbd⟩ := hC.unbounded b
    have hj := j.mem (vertex_mem S.ops S.carrier_mem d) a.2 ((val_mem_subsetCode ordinalValue_injective).2 hd)
    rw [j.fixed] at hj
    exact ⟨_,hj,mem_subsetCode.2 ⟨d,trivial,rfl⟩,ordinalValue_mem_of_lt hbd⟩

private theorem mem_code_union {J : Type*} [Small.{u} J] {e : J → ZFSet.{u}} (he : Function.Injective e)
    (f : J → subsets S.ops S.carrier_mem) :
    subsetCode (vertex κ) (⋃ i, (f i).1) = unionAlong (ZFSet.range e) (graph e (fun i => subsetCode (vertex κ) (f i).1)) := by
  apply ZFSet.ext
  intro z
  simp only [mem_unionAlong,ZFSet.mem_range]
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_subsetCode.1 hz
    obtain ⟨i,hi⟩ := mem_iUnion.1 hx
    exact ⟨_,⟨i,rfl⟩,by rw [valueAt_graph he]; exact mem_subsetCode.2 ⟨x,hi,rfl⟩⟩
  · rintro ⟨_,⟨i,rfl⟩,hz⟩
    rw [valueAt_graph he] at hz
    obtain ⟨x,hx,rfl⟩ := mem_subsetCode.1 hz
    exact mem_subsetCode.2 ⟨x,mem_iUnion.2 ⟨i,hx⟩,rfl⟩

/-- Internal completeness for any ordinal index set fixed by every lift. -/
theorem union_null {J : Type*} [Small.{u} J] (e : J → ZFSet.{u}) (he : Function.Injective e)
    (hd : ZFSet.range e ∈ W) (hfix : ∀ l, (S.lifts l).map (ZFSet.range e) = ZFSet.range e)
    (hpt : ∀ l i, (S.lifts l).map (e i) = e i) (f : J → subsets S.ops S.carrier_mem)
    (hg : graph e (fun i => subsetCode (vertex κ) (f i).1) ∈ W) (hf : ∀ i, f i ∈ S.ideal) :
    ∃ a ∈ S.ideal, a.1 = ⋃ i, (f i).1 := by
  let R := graph e (fun i => subsetCode (vertex κ) (f i).1)
  let a : subsets S.ops S.carrier_mem := ⟨_,S.ops.toSetOperations.iUnion_mem hg⟩
  refine ⟨a,(S.null_iff _).2 ?_,rfl⟩
  intro l hz
  let j := S.lifts l
  change kappaSet κ ∈ j.map (subsetCode (vertex κ) (⋃ i, (f i).1)) at hz
  rw [S.mem_code_union he f,j.unionAlong hd hg,hfix l,mem_unionAlong] at hz
  obtain ⟨_,hx,hz⟩ := hz
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hx
  have hei := S.ops.transitive hd (ZFSet.mem_range.2 ⟨i,rfl⟩)
  change kappaSet κ ∈ valueAt (j.map R) (e i) at hz
  rw [← hpt l i, ← j.eval hg hei, show valueAt R (e i) = _ from valueAt_graph he i] at hz
  exact (S.null_iff _).1 (hf i) l hz

private theorem vertex_interval (b : κ.ord.toType) :
    ZFSet.range (fun a : Iio b => vertex κ a) = vertex κ b := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_range,mem_ordinalValue_iff]
  exact ⟨fun ⟨a,h⟩ => ⟨a.1,a.2,h⟩, fun ⟨a,ha,h⟩ => ⟨⟨a,ha⟩,h⟩⟩

/-- Internal unions indexed by each ordinal below κ are null. -/
theorem union_null_below (b : κ.ord.toType) (f : Iio b → subsets S.ops S.carrier_mem)
    (hg : graph (fun a : Iio b => vertex κ a) (fun i => subsetCode (vertex κ) (f i).1) ∈ W)
    (hf : ∀ i, f i ∈ S.ideal) : ∃ a ∈ S.ideal, a.1 = ⋃ i, (f i).1 :=
  S.union_null (fun a : Iio b => vertex κ a) (ordinalValue_injective.comp Subtype.val_injective)
    ((vertex_interval b).symm ▸ vertex_mem S.ops S.carrier_mem b)
    (fun l => by rw [vertex_interval,(S.lifts l).fixed]) (fun l i => (S.lifts l).fixed i) f hg hf

private theorem diagonal_internal (f : κ.ord.toType → subsets S.ops S.carrier_mem)
    (hg : graph (vertex κ) (fun a => subsetCode (vertex κ) (f a).1) ∈ W) :
    subsetCode (vertex κ) {y | ∃ x < y, y ∈ (f x).1} ∈ W := by
  let p := prodCode (vertex κ) (vertex κ)
  have hp : ZFSet.range p ∈ W := by
    rw [show p = _ from rfl, range_prodCode,range_eq_subsetCode]
    exact S.ops.prod_mem S.carrier_mem S.carrier_mem
  let A := internalAlgebra S.ops.toSetOperations (prodCode_injective ordinalValue_injective ordinalValue_injective)
    (show subsetCode p univ ∈ W from (range_eq_subsetCode p) ▸ hp)
  have hl : Term W p (fun i => vertex κ i.1) := by
    simpa only [p,prodCode,firstCoord_pair] using (Term.input (W := W) (v := p)).first
  have hr : Term W p (fun i => vertex κ i.2) := by
    simpa only [p,prodCode,secondCoord_pair] using (Term.input (W := W) (v := p)).second
  let T := {i : κ.ord.toType × κ.ord.toType | i.1 < i.2 ∧ i.2 ∈ (f i.1).1}
  have hlr : {i : κ.ord.toType × κ.ord.toType | i.1 < i.2} ∈ A := by
    simpa only [vertex,ordinalValue_mem] using S.ops.sep_mem hp hl hr
  have hm : {i : κ.ord.toType × κ.ord.toType | i.2 ∈ (f i.1).1} ∈ A := by
    simpa only [valueAt_graph ordinalValue_injective,val_mem_subsetCode ordinalValue_injective] using
      S.ops.sep_mem hp hr (Term.app (.param hg) hl)
  have hT : subsetCode p T ∈ W := A.inf_mem hlr hm
  have hi := S.ops.image_mem (show ZFSet.range (fun i : T => p i) ∈ W from hT)
    (hr.subst (fun i : T => i.1) .input)
  convert hi using 1
  apply ZFSet.ext
  intro z
  simp only [mem_subsetCode,mem_setOf_eq,ZFSet.mem_range]
  exact ⟨fun ⟨y,⟨x,hxy,hy⟩,he⟩ => ⟨⟨(x,y),hxy,hy⟩,he⟩,
    fun ⟨i,he⟩ => ⟨i.1.2,⟨i.1.1,i.2.1,i.2.2⟩,he⟩⟩

private theorem code_diagonal (f : κ.ord.toType → subsets S.ops S.carrier_mem) :
    subsetCode (vertex κ) {y | ∃ x < y, y ∈ (f x).1} =
      diagonalAlong (kappaSet κ) (graph (vertex κ) (fun x => subsetCode (vertex κ) (f x).1)) := by
  apply ZFSet.ext
  intro z
  rw [mem_diagonalAlong,mem_subsetCode]
  constructor
  · rintro ⟨y,⟨x,hxy,hy⟩,rfl⟩
    exact ⟨mem_subsetCode.2 ⟨y,trivial,rfl⟩,_,ordinalValue_mem_of_lt hxy,
      by rw [valueAt_graph ordinalValue_injective]; exact (val_mem_subsetCode ordinalValue_injective).2 hy⟩
  · rintro ⟨hy,x,hx,hxy⟩
    obtain ⟨y,_,rfl⟩ := mem_subsetCode.1 hy
    obtain ⟨i,hi,rfl⟩ := mem_ordinalValue_iff.1 hx
    rw [valueAt_graph ordinalValue_injective] at hxy
    exact ⟨y,⟨i,hi,(val_mem_subsetCode ordinalValue_injective).1 hxy⟩,rfl⟩

/-- The diagonal union of an internal κ-sequence of null sets is null. -/
theorem diagonal_null (f : κ.ord.toType → subsets S.ops S.carrier_mem)
    (hg : graph (vertex κ) (fun x => subsetCode (vertex κ) (f x).1) ∈ W)
    (hf : ∀ x, f x ∈ S.ideal) :
    ∃ a ∈ S.ideal, a.1 = {y | ∃ x < y, y ∈ (f x).1} := by
  let R := graph (vertex κ) (fun x => subsetCode (vertex κ) (f x).1)
  let a : subsets S.ops S.carrier_mem := ⟨_,S.diagonal_internal f hg⟩
  refine ⟨a,(S.null_iff _).2 ?_,rfl⟩
  intro l hh
  let j := S.lifts l
  change kappaSet κ ∈ j.map (subsetCode (vertex κ) {y | ∃ x < y, y ∈ (f x).1}) at hh
  rw [S.code_diagonal f,j.diagonal S.carrier_mem hg,mem_diagonalAlong] at hh
  obtain ⟨_,z,hz,h⟩ := hh
  obtain ⟨x,_,rfl⟩ := mem_subsetCode.1 hz
  change kappaSet κ ∈ valueAt (j.map R) (vertex κ x) at h
  rw [← j.fixed x, ← j.eval hg (vertex_mem S.ops S.carrier_mem x),
    show valueAt R (vertex κ x) = _ from valueAt_graph ordinalValue_injective x] at h
  exact (S.null_iff (f x)).1 (hf x) l h

end SeedSystem
end
end Forcing
