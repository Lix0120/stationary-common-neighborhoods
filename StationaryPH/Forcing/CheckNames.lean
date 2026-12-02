import StationaryPH.Forcing.ModelCollapse
import StationaryPH.Forcing.ElementaryLift
import StationaryPH.Forcing.Evaluation

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {A : Type} {W : Set ZFSet.{u}} {P : Type u}

def hasCheckTag (g b t p : A) : Fml A :=
  (allSets (fun i y => (hasEdge (i g) (i b) y ⊓ isPair (i p) y (i t)).not)).not

theorem realize_hasCheckTag (hW : Transitive W) (ρ : A → W) (g b t p : A) :
    (hasCheckTag g b t p).Realize ρ ↔ ∃ y, ZFSet.pair (ρ b).1 y ∈ (ρ g).1 ∧ (ρ p).1 = ZFSet.pair y (ρ t).1 := by
  simp only [hasCheckTag,Language.Formula.realize_not,realize_allSets,Language.Formula.realize_inf,
    realize_hasEdge hW,realize_isPair hW,extend,Sum.elim_inl,Sum.elim_inr,not_forall,not_not]
  exact ⟨fun ⟨y,h⟩ => ⟨y.1,h⟩,fun ⟨y,h₁,h₂⟩ => ⟨⟨y,(coordinates_mem hW (ρ g).2 h₁).2⟩,h₁,h₂⟩⟩

def PartialChecks (g t : ZFSet.{u}) : Prop :=
  ∀ a y, ZFSet.pair a y ∈ g →
    (∀ p ∈ y, ∃ b ∈ a, ∃ z, ZFSet.pair b z ∈ g ∧ p = ZFSet.pair z t) ∧
    ∀ b ∈ a, ∃ p ∈ y, ∃ z, ZFSet.pair b z ∈ g ∧ p = ZFSet.pair z t

def isPartialChecks (g t : A) : Fml A :=
  allSets fun i a => allSets fun j y => (hasEdge (j (i g)) (j a) y).imp
    ((allIn y fun k p => exIn (k (j a)) fun l b =>
      hasCheckTag (l (k (j (i g)))) b (l (k (j (i t)))) (l p)) ⊓
     allIn (j a) fun k b => exIn (k y) fun l p =>
      hasCheckTag (l (k (j (i g)))) (l b) (l (k (j (i t)))) p)

theorem realize_isPartialChecks (hW : Transitive W) (ρ : A → W) (g t : A) :
    (isPartialChecks g t).Realize ρ ↔ PartialChecks (ρ g).1 (ρ t).1 := by
  simp only [isPartialChecks,realize_allSets,Language.Formula.realize_imp,realize_allIn hW,realize_exIn hW,
    Language.Formula.realize_inf,realize_hasCheckTag hW,realize_hasEdge hW,extend,Sum.elim_inl,Sum.elim_inr,exists_prop]
  exact ⟨fun H a y h => H ⟨a,(coordinates_mem hW (ρ g).2 h).1⟩ ⟨y,(coordinates_mem hW (ρ g).2 h).2⟩ h,
    fun H a y => H a.1 y.1⟩

theorem PartialChecks.eq_check [Top P] (w : P → ZFSet.{u}) {g : ZFSet.{u}} (hg : PartialChecks g (w ⊤))
    {a y : ZFSet.{u}} (h : ZFSet.pair a y ∈ g) : y = (check a).code w := by
  induction a using ZFSet.inductionOn generalizing y with
  | h a ih =>
    obtain ⟨h₁,h₂⟩ := hg a y h
    apply ZFSet.ext; intro p
    rw [mem_code_check]
    constructor
    · intro hp
      obtain ⟨b,hb,z,hz,rfl⟩ := h₁ p hp
      exact ⟨b,hb,congrArg (fun v => ZFSet.pair v (w ⊤)) (ih b hb hz).symm⟩
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨p,hp,z,hz,rfl⟩ := h₂ b hb
      exact ih b hb hz ▸ hp

private theorem partialChecks_union {C t : ZFSet.{u}} (hC : ∀ g ∈ C, PartialChecks g t) :
    PartialChecks (ZFSet.sUnion C) t := by
  intro a y h
  obtain ⟨g,hg,h⟩ := ZFSet.mem_sUnion.1 h
  obtain ⟨h₁,h₂⟩ := hC g hg a y h
  constructor
  · intro p hp
    obtain ⟨b,hb,z,hz,he⟩ := h₁ p hp
    exact ⟨b,hb,z,ZFSet.mem_sUnion_of_mem hz hg,he⟩
  · intro b hb
    obtain ⟨p,hp,z,hz,he⟩ := h₂ b hb
    exact ⟨p,hp,z,ZFSet.mem_sUnion_of_mem hz hg,he⟩

theorem ZFCMinus.partialChecks [Top P] (M : ZFCMinus W) (w : P → ZFSet.{u}) (ht : w ⊤ ∈ W)
    {a : ZFSet.{u}} (ha : a ∈ W) : ∃ g : W, PartialChecks g.1 (w ⊤) ∧ ZFSet.pair a ((check a).code w) ∈ g.1 := by
  induction a using ZFSet.inductionOn with
  | h a ih =>
    let T : W := ⟨w ⊤,ht⟩
    let A : W := ⟨a,ha⟩
    let φ := isPartialChecks (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr ())) ⊓
      hasLabel (Sum.inr (Sum.inl ())) (Sum.inl ())
    let R (b h : W) := PartialChecks h.1 T.1 ∧ ∃ y, ZFSet.pair b.1 y ∈ h.1
    obtain ⟨C,hC,hgood⟩ := strong_collection M.transitive M.toSeparation M.toCollection φ (fun _ => T) A R
      (fun b h => by simp only [φ,R,Language.Formula.realize_inf,realize_isPartialChecks M.transitive,
        realize_hasLabel M.transitive,Sum.elim_inl,Sum.elim_inr])
      (fun b hb => by
        obtain ⟨h,h₁,h₂⟩ := ih b.1 hb b.2
        exact ⟨h,h₁,_,h₂⟩)
    let g := ZFSet.sUnion C.1
    have hg : g ∈ W := M.union_mem C.2
    have hP : PartialChecks g (w ⊤) := partialChecks_union fun g hg => by
      obtain ⟨_,_,h,_⟩ := hgood ⟨g,M.transitive C.2 hg⟩ hg
      exact h
    have hedge (b : ZFSet.{u}) (hb : b ∈ a) : ZFSet.pair b ((check b).code w) ∈ g := by
      obtain ⟨h,hh,hp,z,hz⟩ := hC ⟨b,M.transitive ha hb⟩ hb
      have he := hp.eq_check w hz
      exact he ▸ ZFSet.mem_sUnion_of_mem hz hh
    let tag (b : a.toSet) : W := ⟨ZFSet.pair ((check b.1).code w) (w ⊤),
      M.pairCode_mem (coordinates_mem M.transitive hg (hedge b.1 b.2)).2 ht⟩
    let ψ := hasCheckTag (Sum.inr (Sum.inr false)) (Sum.inl ()) (Sum.inr (Sum.inr true)) (Sum.inr (Sum.inl ()))
    let ρ : Bool → W := Bool.rec (⟨g,hg⟩ : W) T
    have hi := replacement M.transitive M.toSeparation M.toCollection ψ ρ A tag (fun b p => by
      rw [show ψ = _ from rfl,realize_hasCheckTag M.transitive]
      constructor
      · rintro ⟨z,hz,he⟩
        exact Subtype.ext (he.trans (congrArg (fun y => ZFSet.pair y (w ⊤)) (hP.eq_check w hz)))
      · rintro rfl
        exact ⟨_,hedge b b.2,rfl⟩)
    have he : ZFSet.range (fun b => (tag b).1) = (check a).code w := by
      apply ZFSet.ext; intro p; rw [ZFSet.mem_range,mem_code_check]
      exact ⟨fun ⟨b,hb⟩ => ⟨b,b.2,hb⟩,fun ⟨b,hb,he⟩ => ⟨⟨b,hb⟩,he⟩⟩
    have hy : (check a).code w ∈ W := he ▸ hi
    let y := (check a).code w
    let g' := insert (ZFSet.pair a y) g
    refine ⟨⟨g',M.insert_mem (M.pairCode_mem ha hy) hg⟩,?_,ZFSet.mem_insert_iff.2 (Or.inl rfl)⟩
    intro b z hz
    rcases ZFSet.mem_insert_iff.1 hz with h | h
    · obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.1 h
      constructor
      · intro p hp
        obtain ⟨c,hc,hp⟩ := (mem_code_check w b p).1 hp
        exact ⟨c,hc,_,ZFSet.mem_insert_iff.2 (Or.inr (hedge c hc)),hp.symm⟩
      · intro c hc
        exact ⟨_,(mem_code_check w b _).2 ⟨c,hc,rfl⟩,_,ZFSet.mem_insert_iff.2 (Or.inr (hedge c hc)),rfl⟩
    · obtain ⟨h₁,h₂⟩ := hP b z h
      constructor
      · intro p hp
        obtain ⟨c,hc,d,hd,he⟩ := h₁ p hp
        exact ⟨c,hc,d,ZFSet.mem_insert_iff.2 (Or.inr hd),he⟩
      · intro c hc
        obtain ⟨p,hp,d,hd,he⟩ := h₂ c hc
        exact ⟨p,hp,d,ZFSet.mem_insert_iff.2 (Or.inr hd),he⟩

theorem ZFCMinus.checkCode_mem [Top P] (M : ZFCMinus W) (w : P → ZFSet.{u}) (ht : w ⊤ ∈ W)
    {a : ZFSet.{u}} (ha : a ∈ W) : (check a).code w ∈ W := by
  obtain ⟨g,_,hg⟩ := M.partialChecks w ht ha
  exact (coordinates_mem M.transitive g.2 hg).2

def isCheck (a y t : A) : Fml A :=
  (allSets (fun i g => (isPartialChecks g (i t) ⊓ hasEdge g (i a) (i y)).not)).not

theorem realize_isCheck (hW : Transitive W) (ρ : A → W) (a y t : A) :
    (isCheck a y t).Realize ρ ↔ ∃ g : W, PartialChecks g.1 (ρ t).1 ∧ ZFSet.pair (ρ a).1 (ρ y).1 ∈ g.1 := by
  simp only [isCheck,Language.Formula.realize_not,realize_allSets,Language.Formula.realize_inf,
    realize_isPartialChecks hW,realize_hasEdge hW,extend,Sum.elim_inl,Sum.elim_inr,not_forall,not_not]

theorem realize_isCheck_iff [Top P] (M : ZFCMinus W) (ρ : A → W) (a y t : A)
    (w : P → ZFSet.{u}) (ht : (ρ t).1 = w ⊤) :
    (isCheck a y t).Realize ρ ↔ (ρ y).1 = (check (ρ a).1).code w := by
  rw [realize_isCheck M.transitive,ht]
  constructor
  · rintro ⟨_,hp,he⟩; exact hp.eq_check w he
  · intro he
    obtain ⟨g,hg,h'⟩ := M.partialChecks w (ht ▸ (ρ t).2) (ρ a).2
    exact ⟨g,hg,he.symm ▸ h'⟩

theorem map_check {R : Type u} [Top P] [Top R] {M N : Set ZFSet.{u}} (hM : ZFCMinus M) (hN : Transitive N)
    (j : M ↪ₑ[setLanguage] N) (w : P → ZFSet.{u}) (v : R → ZFSet.{u}) (ht : w ⊤ ∈ M)
    (hjt : (j ⟨w ⊤,ht⟩).1 = v ⊤) (a : M) :
    (j ⟨(check a.1).code w,hM.checkCode_mem w ht a.2⟩).1 = (check (j a).1).code v := by
  let ρ : Fin 3 → M := ![a,⟨(check a.1).code w,hM.checkCode_mem w ht a.2⟩,⟨w ⊤,ht⟩]
  have h := (j.map_formula _ ρ).2 ((realize_isCheck_iff hM ρ 0 1 2 w rfl).2 rfl)
  obtain ⟨g,hg,h'⟩ := (realize_isCheck hN (j ∘ ρ) 0 1 2).1 h
  change PartialChecks g.1 (j ⟨w ⊤,ht⟩).1 at hg
  rw [hjt] at hg
  exact hg.eq_check v h'

end
end Forcing.SetFormula
