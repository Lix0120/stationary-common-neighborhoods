import StationaryPH.InternalSets

namespace Extraction.InternalSets

open Set Cardinal
universe u
noncomputable section

private theorem pair_coordinates {r x y : ZFSet.{u}} (h : ZFSet.pair x y ∈ r) :
    x ∈ ZFSet.sUnion (ZFSet.sUnion r) ∧ y ∈ ZFSet.sUnion (ZFSet.sUnion r) := by
  have hxy : ({x,y} : ZFSet) ∈ ZFSet.sUnion r :=
    ZFSet.mem_sUnion_of_mem (ZFSet.mem_pair.2 (Or.inr rfl) : ({x,y} : ZFSet) ∈ ZFSet.pair x y) h
  exact ⟨ZFSet.mem_sUnion_of_mem (ZFSet.mem_pair.2 (Or.inl rfl)) hxy,
    ZFSet.mem_sUnion_of_mem (ZFSet.mem_pair.2 (Or.inr rfl)) hxy⟩

/-- The vertical and horizontal sections of a binary relation. -/
def sectionAt (r x : ZFSet.{u}) : ZFSet.{u} :=
  (ZFSet.sUnion (ZFSet.sUnion r)).sep fun y => ZFSet.pair x y ∈ r

def inverseSectionAt (r y : ZFSet.{u}) : ZFSet.{u} :=
  (ZFSet.sUnion (ZFSet.sUnion r)).sep fun x => ZFSet.pair x y ∈ r

@[simp] theorem mem_sectionAt {r x y : ZFSet.{u}} :
    y ∈ sectionAt r x ↔ ZFSet.pair x y ∈ r := by
  rw [sectionAt, ZFSet.mem_sep]; exact ⟨And.right, fun h => ⟨(pair_coordinates h).2,h⟩⟩

@[simp] theorem mem_inverseSectionAt {r x y : ZFSet.{u}} :
    x ∈ inverseSectionAt r y ↔ ZFSet.pair x y ∈ r := by
  rw [inverseSectionAt, ZFSet.mem_sep]; exact ⟨And.right, fun h => ⟨(pair_coordinates h).1,h⟩⟩

/-- Evaluation by the union of the section. For a function graph the section is a singleton. -/
def valueAt (r x : ZFSet.{u}) : ZFSet.{u} := ZFSet.sUnion (sectionAt r x)
def inverseValueAt (r x : ZFSet.{u}) : ZFSet.{u} := ZFSet.sUnion (inverseSectionAt r x)

@[simp] theorem valueAt_graph {K : Type*} [Small.{u} K] {v f : K → ZFSet.{u}}
    (hv : Function.Injective v) (x : K) : valueAt (graph v f) (v x) = f x := by
  have he : sectionAt (graph v f) (v x) = {f x} := by
    apply ZFSet.ext
    intro z
    simp only [mem_sectionAt,pair_mem_graph,ZFSet.mem_singleton]
    exact ⟨fun ⟨a,ha,he⟩ => (hv ha ▸ he).symm, fun h => ⟨x,rfl,h.symm⟩⟩
  simp [valueAt, he]

@[simp] theorem inverseValueAt_graph {K : Type*} [Small.{u} K] {v f : K → ZFSet.{u}}
    (hf : Function.Injective f) (x : K) : inverseValueAt (graph v f) (f x) = v x := by
  have he : inverseSectionAt (graph v f) (f x) = {v x} := by
    apply ZFSet.ext
    intro z
    simp only [mem_inverseSectionAt,pair_mem_graph,ZFSet.mem_singleton]
    exact ⟨fun ⟨a,he,ha⟩ => (hf ha ▸ he).symm, fun h => ⟨x,h.symm,rfl⟩⟩
  simp [inverseValueAt, he]

def firstCoord (p : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sUnion ((ZFSet.sUnion p).sep fun x => ∃ y ∈ ZFSet.sUnion p, p = ZFSet.pair x y)
def secondCoord (p : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sUnion ((ZFSet.sUnion p).sep fun y => ∃ x ∈ ZFSet.sUnion p, p = ZFSet.pair x y)

private theorem coord_bound (x y : ZFSet.{u}) :
    x ∈ ZFSet.sUnion (ZFSet.pair x y) ∧ y ∈ ZFSet.sUnion (ZFSet.pair x y) := by
  simpa using pair_coordinates (ZFSet.mem_singleton.2 rfl : ZFSet.pair x y ∈ ({ZFSet.pair x y} : ZFSet))

@[simp] theorem firstCoord_pair (x y : ZFSet.{u}) : firstCoord (ZFSet.pair x y) = x := by
  have he : (ZFSet.sUnion (ZFSet.pair x y)).sep
      (fun a => ∃ b ∈ ZFSet.sUnion (ZFSet.pair x y), ZFSet.pair x y = ZFSet.pair a b) = {x} := by
    apply ZFSet.ext
    intro z
    simp only [ZFSet.mem_sep, ZFSet.pair_inj, ZFSet.mem_singleton]
    exact ⟨fun ⟨_,_,_,hx,_⟩ => hx.symm, fun h => h.symm ▸
      ⟨(coord_bound x y).1, y, (coord_bound x y).2, rfl,rfl⟩⟩
  rw [firstCoord, he, ZFSet.sUnion_singleton]

@[simp] theorem secondCoord_pair (x y : ZFSet.{u}) : secondCoord (ZFSet.pair x y) = y := by
  have he : (ZFSet.sUnion (ZFSet.pair x y)).sep
      (fun b => ∃ a ∈ ZFSet.sUnion (ZFSet.pair x y), ZFSet.pair x y = ZFSet.pair a b) = {y} := by
    apply ZFSet.ext
    intro z
    simp only [ZFSet.mem_sep, ZFSet.pair_inj, ZFSet.mem_singleton]
    exact ⟨fun ⟨_,_,_,_,hy⟩ => hy.symm, fun h => h.symm ▸
      ⟨(coord_bound x y).2, x, (coord_bound x y).1, rfl,rfl⟩⟩
  rw [secondCoord, he, ZFSet.sUnion_singleton]

variable {W : Set ZFSet.{u}} {K : Type u}

/-- Terms in one variable with parameters in the class, using the indicated
set operations. -/
inductive Term (W : Set ZFSet.{u}) {K : Type u} (v : K → ZFSet.{u}) : (K → ZFSet.{u}) → Prop
  | input : Term W v v
  | param {x : ZFSet.{u}} (hx : x ∈ W) : Term W v (fun _ => x)
  | pair {f g} : Term W v f → Term W v g → Term W v (fun x => ZFSet.pair (f x) (g x))
  | upair {f g} : Term W v f → Term W v g → Term W v (fun x => ({f x, g x} : ZFSet))
  | union {f g} : Term W v f → Term W v g → Term W v (fun x => f x ∪ g x)
  | diff {f g} : Term W v f → Term W v g → Term W v (fun x => f x \ g x)
  | insert {f g} : Term W v f → Term W v g → Term W v (fun x => insert (f x) (g x))
  | first {f} : Term W v f → Term W v (fun x => firstCoord (f x))
  | second {f} : Term W v f → Term W v (fun x => secondCoord (f x))
  | app {f g} : Term W v f → Term W v g → Term W v (fun x => valueAt (f x) (g x))
  | inv {f g} : Term W v f → Term W v g → Term W v (fun x => inverseValueAt (f x) (g x))
  | fiber {f g} : Term W v f → Term W v g → Term W v (fun x => sectionAt (f x) (g x))

/-- Substitution for the free variable. -/
theorem Term.subst {L : Type u} {v : K → ZFSet.{u}} {w : L → ZFSet.{u}} {f : K → ZFSet.{u}}
    (h : Term W v f) (g : L → K) (hg : Term W w (fun x => v (g x))) :
    Term W w (fun x => f (g x)) := by
  induction h with
  | input => exact hg
  | param hp => exact .param hp
  | pair _ _ ih jh => exact .pair ih jh
  | upair _ _ ih jh => exact .upair ih jh
  | union _ _ ih jh => exact .union ih jh
  | diff _ _ ih jh => exact .diff ih jh
  | insert _ _ ih jh => exact .insert ih jh
  | first _ ih => exact .first ih
  | second _ ih => exact .second ih
  | app _ _ ih jh => exact .app ih jh
  | inv _ _ ih jh => exact .inv ih jh
  | fiber _ _ ih jh => exact .fiber ih jh

/-- Separation for atomic formulas in these terms and Replacement for the terms. -/
structure SeparationReplacement (W : Set ZFSet.{u}) extends SetOperations W : Prop where
  prod_mem : ∀ {x y : ZFSet.{u}}, x ∈ W → y ∈ W → ZFSet.prod x y ∈ W
  image_mem : ∀ {L : Type u} {v f : L → ZFSet.{u}}, ZFSet.range v ∈ W →
    Term W v f → ZFSet.range f ∈ W
  sep_mem : ∀ {L : Type u} {v f g : L → ZFSet.{u}}, ZFSet.range v ∈ W →
    Term W v f → Term W v g → subsetCode v {x | f x ∈ g x} ∈ W
  sep_eq : ∀ {L : Type u} {v f g : L → ZFSet.{u}}, ZFSet.range v ∈ W →
    Term W v f → Term W v g → subsetCode v {x | f x = g x} ∈ W

def prodCode {L : Type u} (v : K → ZFSet.{u}) (w : L → ZFSet.{u}) (a : K × L) :
    ZFSet.{u} := ZFSet.pair (v a.1) (w a.2)

def finCode (v : K → ZFSet.{u}) (F : Finset K) : ZFSet.{u} := subsetCode v (F : Set K)

theorem prodCode_injective {L : Type u} {v : K → ZFSet.{u}} {w : L → ZFSet.{u}}
    (hv : Function.Injective v) (hw : Function.Injective w) : Function.Injective (prodCode v w) :=
  fun _ _ h => Prod.ext (hv (ZFSet.pair_inj.mp h).1) (hw (ZFSet.pair_inj.mp h).2)

theorem finCode_injective {v : K → ZFSet.{u}} (hv : Function.Injective v) :
    Function.Injective (finCode v) := by
  intro a b h
  ext x
  exact (val_mem_subsetCode hv).symm.trans ((congrArg (v x ∈ ·) h).to_iff.trans (val_mem_subsetCode hv))

@[simp] theorem finCode_insert [DecidableEq K] (v : K → ZFSet.{u}) (x : K) (F : Finset K) :
    finCode v (insert x F) = insert (v x) (finCode v F) := by
  apply ZFSet.ext
  intro z
  simp only [finCode, mem_subsetCode, Finset.mem_coe, Finset.mem_insert, ZFSet.mem_insert_iff]
  aesop

theorem range_eq_subsetCode (v : K → ZFSet.{u}) : ZFSet.range v = subsetCode v univ := by
  apply ZFSet.ext
  simp [ZFSet.mem_range]

theorem range_prodCode {L : Type u} (v : K → ZFSet.{u}) (w : L → ZFSet.{u}) :
    ZFSet.range (prodCode v w) = ZFSet.prod (ZFSet.range v) (ZFSet.range w) := by
  apply ZFSet.ext
  intro z
  simp only [ZFSet.mem_range, ZFSet.mem_prod, Prod.exists, prodCode]
  aesop

/-- The two bijections in the transitive class are specified by their function graphs. -/
structure Coding (W : Set ZFSet.{u}) {K : Type u} (v : K → ZFSet.{u}) where
  pair : K × K ≃ K
  q : Finset K ≃ K
  pair_mem : graph (prodCode v v) (v ∘ pair) ∈ W
  q_mem : graph (finCode v) (v ∘ q) ∈ W

namespace Coding
variable {v : K → ZFSet.{u}} (hW : SeparationReplacement W)
    (hv : Function.Injective v) (hK : subsetCode v univ ∈ W) (D : Coding W v)

include hK in
private theorem range_mem : ZFSet.range v ∈ W := (range_eq_subsetCode v).symm ▸ hK

include hv in
private theorem left_rightTerm {L : Type u} {w : L → ZFSet.{u}} {g : L → K}
    (hg : Term W w (v ∘ g)) :
    Term W w (fun a => v (D.pair.symm (g a)).1) ∧ Term W w (fun a => v (D.pair.symm (g a)).2) := by
  have h := Term.inv (.param D.pair_mem) hg
  have he (z : K) : inverseValueAt (graph (prodCode v v) (v ∘ D.pair)) (v z) =
      prodCode v v (D.pair.symm z) := by
    convert inverseValueAt_graph (v := prodCode v v) (hf := hv.comp D.pair.injective) (D.pair.symm z) using 1
    simp
  exact ⟨by simpa only [Function.comp_apply, he, prodCode, firstCoord_pair] using h.first,
    by simpa only [Function.comp_apply, he, prodCode, secondCoord_pair] using h.second⟩

include hv in
private theorem pairTerm {L : Type u} {w : L → ZFSet.{u}} {f g : L → K}
    (hf : Term W w (v ∘ f)) (hg : Term W w (v ∘ g)) :
    Term W w (fun a => v (D.pair (f a, g a))) := by
  have he (a b : K) : valueAt (graph (prodCode v v) (v ∘ D.pair)) (ZFSet.pair (v a) (v b)) =
      v (D.pair (a,b)) := valueAt_graph (prodCode_injective hv hv) (a,b)
  simpa only [Function.comp_apply, he] using (Term.app (.param D.pair_mem) (.pair hf hg))

include hv in
private theorem finiteTerm {L : Type u} {w : L → ZFSet.{u}} {g : L → K}
    (hg : Term W w (v ∘ g)) : Term W w (fun a => finCode v (D.q.symm (g a))) := by
  have he (a : K) : inverseValueAt (graph (finCode v) (v ∘ D.q)) (v a) = finCode v (D.q.symm a) := by
    convert inverseValueAt_graph (v := finCode v) (hf := hv.comp D.q.injective) (D.q.symm a) using 1
    simp
  simpa only [Function.comp_apply, he] using (Term.inv (.param D.q_mem) hg)

include hv in
private theorem codeTerm {L : Type u} {w : L → ZFSet.{u}} {g : L → Finset K}
    (hg : Term W w (finCode v ∘ g)) : Term W w (fun a => v (D.q (g a))) := by
  simpa only [Function.comp_apply, valueAt_graph (finCode_injective hv)] using
    (Term.app (.param D.q_mem) hg)

/-- Internal ordinal and finite-set operations, derived from the two graphs and
Separation and Replacement for set terms. -/
def internalCodes [LinearOrder K] (hlt : ∀ a b : K, a < b ↔ v a ∈ v b) :
    InternalCodes K (internalAlgebra hW.toSetOperations hv hK) := by
  let l := fun x => (D.pair.symm x).1
  let r := fun x => (D.pair.symm x).2
  have hlr := D.left_rightTerm hv (g := id) (.input : Term W v v)
  have hl : Term W v (v ∘ l) := hlr.1
  have hr : Term W v (v ∘ r) := hlr.2
  have hrange := range_mem hK
  refine {
    pair := D.pair, q := D.q, functions := {f | Term W v (v ∘ f)}
    identity := .input
    const := fun x => .param (hW.transitive hK (mem_subsetCode.2 ⟨x,trivial,rfl⟩))
    comp := fun hf hg => hf.subst _ hg
    left := hl, right := hr
    pairing := fun hf hg => D.pairTerm hv hf hg
    insertion := ?_, preimage_mem := ?_, exists_mem := ?_, lt_mem := ?_, fin_mem := ?_ }
  · apply D.codeTerm hv
    have hi := Term.insert hr (D.finiteTerm hv hl)
    change Term W v (fun a => finCode v (insert (r a) (D.q.symm (l a))))
    simp only [finCode_insert]
    exact hi
  · intro f S hf hS
    change subsetCode v (f ⁻¹' S) ∈ W
    have h := hW.sep_mem hrange hf (.param hS)
    simpa only [val_mem_subsetCode hv, Function.comp_apply] using h
  · intro S hS
    change subsetCode v {x | ∃ y, D.pair (x,y) ∈ S} ∈ W
    have h := hW.image_mem (show ZFSet.range (fun x : S => v x) ∈ W from hS)
      (hl.subst (fun x : S => x.1) .input)
    convert h using 1
    apply ZFSet.ext
    intro z
    simp only [mem_subsetCode, mem_setOf_eq, ZFSet.mem_range, Subtype.exists, Function.comp_apply]
    constructor
    · rintro ⟨x,⟨y,hy⟩,rfl⟩
      exact ⟨⟨D.pair (x,y),hy⟩,by simp [l]⟩
    · rintro ⟨t,rfl⟩
      exact ⟨l t, ⟨r t, by simpa only [l,r, Prod.mk.eta, D.pair.apply_symm_apply] using t.2⟩, rfl⟩
  · change subsetCode v {w | l w < r w} ∈ W
    simpa only [hlt, Function.comp_apply] using hW.sep_mem hrange hl hr
  · change subsetCode v {w | r w ∈ D.q.symm (l w)} ∈ W
    simpa only [Function.comp_apply, finCode, val_mem_subsetCode hv, Finset.mem_coe] using
      hW.sep_mem hrange hr (D.finiteTerm hv hl)

/-- A coded internal relation gives the actual function graph of its sequence of rows. -/
theorem rowGraph_mem [LinearOrder K] (hlt : ∀ a b : K, a < b ↔ v a ∈ v b)
    {r : K → K → Prop} (hr : (D.internalCodes hW hv hK hlt).relation r ∈
      internalAlgebra hW.toSetOperations hv hK) :
    graph v (fun a => subsetCode v {b | r a b}) ∈ W := by
  let p := prodCode v v
  have hp : ZFSet.range p ∈ W := by
    rw [show p = prodCode v v from rfl, range_prodCode]
    exact hW.prod_mem (range_mem hK) (range_mem hK)
  have hl : Term W p (fun a => v a.1) := by
    simpa only [p,prodCode,firstCoord_pair] using (Term.input (W := W) (v := p)).first
  have hs : Term W p (fun a => v a.2) := by
    simpa only [p,prodCode,secondCoord_pair] using (Term.input (W := W) (v := p)).second
  let S := (D.internalCodes hW hv hK hlt).relation r
  let R := subsetCode p {a | r a.1 a.2}
  have hR : R ∈ W := by
    let t := D.pairTerm hv (f := Prod.fst) (g := Prod.snd) hl hs
    have h := hW.sep_mem hp t (.param (show subsetCode v S ∈ W from hr))
    have he (a : K × K) : v (D.pair (a.1,a.2)) ∈ subsetCode v S ↔ r a.1 a.2 := by
      rw [val_mem_subsetCode hv]
      exact (D.internalCodes hW hv hK hlt).mem_relation r a.1 a.2
    simpa only [he] using h
  have he (a : K) : sectionAt R (v a) = subsetCode v {b | r a b} := by
    apply ZFSet.ext
    intro z
    simp only [R, p, mem_sectionAt, mem_subsetCode, Prod.exists, prodCode,
      mem_setOf_eq, ZFSet.pair_inj]
    constructor
    · rintro ⟨x,y,hr,hx,hy⟩
      exact ⟨y,hv hx ▸ hr,hy⟩
    · rintro ⟨y,hr,rfl⟩; exact ⟨a,y,hr,rfl,rfl⟩
  have h := hW.image_mem (range_mem hK) (Term.pair .input (Term.fiber (.param hR) .input))
  simpa only [he,graph] using h

theorem natCode_succ (n : ℕ) : natCode.{u} (n+1) = insert (natCode n) (natCode n) := rfl

private theorem natCode_lt {m n : ℕ} (h : m < n) : natCode.{u} m ∈ natCode n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [natCode_succ, ZFSet.mem_insert_iff]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact Or.inr (ih h)
    · exact Or.inl rfl

theorem natCode_injective : Function.Injective natCode.{u} := by
  intro m n h
  rcases lt_trichotomy m n with H | H | H
  · exact (ZFSet.mem_irrefl _ (h ▸ natCode_lt H)).elim
  · exact H
  · exact (ZFSet.mem_irrefl _ (h.symm ▸ natCode_lt H)).elim

include hW hK in
private theorem natCode_mem (n : ℕ) : natCode.{u} n ∈ W := by
  induction n with
  | zero =>
    have h := hW.diff_mem hK hK
    convert h using 1
    apply ZFSet.ext
    intro x
    change (x ∈ (∅ : ZFSet)) ↔ _
    simp
  | succ n ih =>
    rw [natCode_succ]
    have he : insert (natCode.{u} n) (natCode n) =
        ZFSet.sUnion ({natCode n, ({natCode n, natCode n} : ZFSet)} : ZFSet) := by
      apply ZFSet.ext; simp [ZFSet.sUnion_pair, or_comm]
    rw [he]
    exact hW.sUnion_mem (hW.pair_mem ih (hW.pair_mem ih ih))

/-- The graph of a coloring with actual two-element subsets as arguments. -/
def coloringGraphWith {C : Type*} (v : K → ZFSet.{u}) (w : C → ZFSet.{u}) (c : PairColoring K C) : ZFSet.{u} :=
  graph (fun e => finCode v (pairEquivFinset K e).1) (w ∘ c)

abbrev coloringGraph (v : K → ZFSet.{u}) (c : PairColoring K) := coloringGraphWith v natCode c

theorem finCode_pair [DecidableEq K] (a b : K) :
    finCode v {a,b} = ({v a, v b} : ZFSet.{u}) := by
  apply ZFSet.ext; intro z
  simp [finCode,mem_subsetCode,Finset.mem_insert,or_comm,eq_comm]
  aesop

include hv in
theorem edge_iff [LinearOrder K] {C : Type*} {w : C → ZFSet.{u}} (hw : Function.Injective w)
    (c : PairColoring K C) (i : C) (a b : K) :
    ZFSet.pair ({v a,v b} : ZFSet) (w i) ∈ coloringGraphWith v w c ↔ b ∈ neighbors c i a := by
  classical
  unfold coloringGraphWith
  rw [pair_mem_graph, ← finCode_pair]
  constructor
  · rintro ⟨e,he,hc⟩
    have hpair := finCode_injective hv he
    have hab : a ≠ b := by
      intro hab
      have hcard := (pairEquivFinset K e).2
      simp [hpair,hab] at hcard
    let p : {p : Sym2 K // ¬ p.IsDiag} := ⟨s(a,b), fun h => hab (Sym2.mk_isDiag_iff.mp h)⟩
    have heq : e = p := (pairEquivFinset K).injective
      (Subtype.ext (hpair.trans (pairEquivFinset_mk a b hab).symm))
    have hcolor : c e = i := hw hc
    rw [heq] at hcolor
    exact ⟨hab,hcolor⟩
  · rintro ⟨hab,hc⟩
    exact ⟨⟨s(a,b), fun h => hab (Sym2.mk_isDiag_iff.mp h)⟩,
      congrArg (finCode v) (pairEquivFinset_mk a b hab), congrArg w hc⟩

/-- The color-i edge relation is internal for each color of an internal coloring. -/
theorem edges_mem [LinearOrder K] (hlt : ∀ a b : K, a < b ↔ v a ∈ v b)
    (c : PairColoring K) (hc : coloringGraph v c ∈ W) (i : ℕ) :
    (D.internalCodes hW hv hK hlt).relation (fun x y => y ∈ neighbors c i x) ∈
      internalAlgebra hW.toSetOperations hv hK := by
  have hlr := D.left_rightTerm hv (g := id) (.input : Term W v v)
  simpa only [id_eq,edge_iff hv natCode_injective c] using hW.sep_mem (range_mem hK)
    (Term.pair (Term.upair hlr.1 hlr.2) (.param (natCode_mem hW hK i))) (.param hc)

end Coding

end
end Extraction.InternalSets
