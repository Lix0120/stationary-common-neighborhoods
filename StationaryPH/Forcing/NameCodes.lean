import StationaryPH.Forcing.Lift
import Mathlib.SetTheory.ZFC.Rank

namespace Forcing
open Set FirstOrder Extraction.InternalSets SetFormula
universe u
noncomputable section

/-- The elements of a family of names are sets of pairs with first coordinate in
the family and second coordinate in the poset. -/
def IsNameFamily (D V : ZFSet.{u}) : Prop := ∀ z ∈ D, ∀ p ∈ z,
  ∃ a ∈ D, ∃ q ∈ V, p = ZFSet.pair a q

def SetFormula.isNameFamily {A : Type} (d v : A) : Fml A :=
  allIn d fun i z => allIn z fun j p =>
    exIn (j (i d)) fun k a => exIn (k (j (i v))) fun t q => isPair (t (k p)) (t a) q

theorem SetFormula.realize_isNameFamily {W : Set ZFSet.{u}} (hW : SetFormula.Transitive W)
    {A : Type} (ρ : A → W) (d v : A) :
    (isNameFamily d v).Realize ρ ↔ IsNameFamily (ρ d).1 (ρ v).1 := by
  simp only [isNameFamily,realize_allIn hW,realize_exIn hW,realize_isPair hW,
    extend,Sum.elim_inl,Sum.elim_inr,exists_prop,IsNameFamily]

private def children (D : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun p : (ZFSet.sUnion D).toSet => firstCoord p

private theorem mem_children (D z : ZFSet.{u}) :
    z ∈ children D ↔ ∃ a ∈ D, ∃ p ∈ a, firstCoord p = z := by
  rw [children,ZFSet.mem_range]
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨a,ha,hp⟩ := ZFSet.mem_sUnion.1 p.2
    exact ⟨a,ha,_,hp,rfl⟩
  · rintro ⟨a,ha,p,hp,rfl⟩
    exact ⟨⟨p,ZFSet.mem_sUnion_of_mem hp ha⟩,rfl⟩

private theorem children_mem {M : Set ZFSet.{u}} (hM : SeparationReplacement M) {d : ZFSet.{u}} (hd : d ∈ M) :
    children d ∈ M := by
  let a := ZFSet.sUnion d
  let s (i : Shrink.{u} a.toSet) := ((equivShrink a.toSet).symm i).val
  have he : ZFSet.range s = a := by
    apply ZFSet.ext; intro z
    rw [ZFSet.mem_range]
    exact ⟨fun ⟨i,h⟩ => h ▸ ((equivShrink a.toSet).symm i).prop,
      fun h => ⟨equivShrink a.toSet ⟨z,h⟩,by simp [s]⟩⟩
  have hi := hM.image_mem (show ZFSet.range s ∈ M from he.symm ▸ hM.sUnion_mem hd) (.first .input)
  have he' : children d = ZFSet.range (fun i => firstCoord (s i)) := by
    apply ZFSet.ext; intro z; rw [children,ZFSet.mem_range,ZFSet.mem_range]
    exact ⟨fun ⟨p,hp⟩ => ⟨equivShrink a.toSet p,by simpa [s] using hp⟩,
      fun ⟨i,h⟩ => ⟨(equivShrink a.toSet).symm i,h⟩⟩
  exact he'.symm ▸ hi

private def level (z : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => {z}
  | n+1 => children (level z n)

private def subnames (z : ZFSet.{u}) : ZFSet.{u} := ZFSet.sUnion (ZFSet.range (level z))

private theorem mem_subnames {z a : ZFSet.{u}} : a ∈ subnames z ↔ ∃ n, a ∈ level z n := by
  simp [subnames,ZFSet.mem_range]

theorem exists_nameFamily {P : Type u} {M : Set ZFSet.{u}} (hM : SeparationReplacement M) (hω : ClosedOmega M)
    (w : P → ZFSet.{u}) (τ : Name P) (hτ : τ.code w ∈ M) :
    ∃ D ∈ M, τ.code w ∈ D ∧ IsNameFamily D (ZFSet.range w) := by
  let z := τ.code w
  have hl : ∀ n, level z n ∈ M := by
    intro n
    induction n with
    | zero => simpa only [level,ZFSet.pair_eq_singleton] using hM.pair_mem hτ hτ
    | succ n ih => exact children_mem hM ih
  have hI := hM.range_mem (hω (level z) hl)
  rw [graphRange_graph] at hI
  refine ⟨subnames z,hM.sUnion_mem hI,mem_subnames.2 ⟨0,ZFSet.mem_singleton.2 rfl⟩,?_⟩
  have hname (n : ℕ) (a : ZFSet.{u}) (ha : a ∈ level z n) : ∃ s : Name P, s.code w = a := by
    induction n generalizing a with
    | zero => exact ⟨τ,(ZFSet.mem_singleton.1 ha).symm⟩
    | succ n ih =>
      obtain ⟨b,hb,p,hp,rfl⟩ := (mem_children _ _).1 ha
      obtain ⟨⟨I,c,t⟩,rfl⟩ := ih b hb
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.1 hp
      exact ⟨c i,(firstCoord_pair _ _).symm⟩
  intro a ha p hp
  obtain ⟨n,hn⟩ := mem_subnames.1 ha
  obtain ⟨⟨I,c,t⟩,he⟩ := hname n a hn
  obtain ⟨i,hi⟩ := ZFSet.mem_range.1 (he.symm ▸ hp)
  refine ⟨(c i).code w,mem_subnames.2 ⟨n+1,(mem_children _ _).2 ⟨a,hn,p,hp,?_⟩⟩,w (t i),ZFSet.mem_range.2 ⟨_,rfl⟩,hi.symm⟩
  rw [← hi]; exact firstCoord_pair _ _

theorem exists_code_of_nameFamily {P : Type u} (w : P → ZFSet.{u}) {d : ZFSet.{u}} (hd : IsNameFamily d (ZFSet.range w))
    {z : ZFSet.{u}} (hz : z ∈ d) : ∃ τ : Name P, τ.code w = z := by
  induction z using (InvImage.wf ZFSet.rank Ordinal.lt_wf).induction with
  | h z ih =>
    let I := Shrink.{u} z.toSet
    let t (i : I) := (equivShrink z.toSet).symm i
    have H (i : I) : ∃ (a : ZFSet.{u}) (p : P), a ∈ d ∧ (t i).val = ZFSet.pair a (w p) := by
      obtain ⟨a,ha,q,hq,he⟩ := hd z hz _ (t i).prop
      obtain ⟨p,rfl⟩ := ZFSet.mem_range.1 hq
      exact ⟨a,p,ha,he⟩
    choose a p ha hpair using H
    have hr (i : I) : (a i).rank < z.rank := by
      have h₁ : a i ∈ ({a i,w (p i)} : ZFSet) := ZFSet.mem_pair.2 (Or.inl rfl)
      have h₂ : ({a i,w (p i)} : ZFSet) ∈ ZFSet.pair (a i) (w (p i)) := ZFSet.mem_pair.2 (Or.inr rfl)
      exact (ZFSet.rank_lt_of_mem h₁).trans ((ZFSet.rank_lt_of_mem h₂).trans
        (ZFSet.rank_lt_of_mem (hpair i ▸ (t i).prop)))
    choose c hc using fun i => ih (a i) (hr i) (ha i)
    refine ⟨.mk I c p,?_⟩
    apply ZFSet.ext; intro y
    rw [Name.code,ZFSet.mem_range]
    constructor
    · rintro ⟨i,rfl⟩
      change ZFSet.pair ((c i).code w) (w (p i)) ∈ z
      rw [hc,← hpair]; exact (t i).prop
    · intro hy
      let i := equivShrink z.toSet ⟨y,hy⟩
      exact ⟨i,by simp only [hc,← hpair,t,i,Equiv.symm_apply_apply]⟩

namespace SetFormula.PosetIn

variable {P R : Type u} [Preorder P] [Preorder R] {M N : Set ZFSet.{u}} {w : P → ZFSet.{u}} {v : R → ZFSet.{u}}
    (m : PosetIn M w) (n : PosetIn N v) (j : M ↪ₑ[setLanguage] N)
    (hM : SeparationReplacement M) (hN : SetFormula.Transitive N) (hω : ClosedOmega M)
    (hcarrier : (j ⟨ZFSet.range w,m.carrier⟩).1 = ZFSet.range v)

omit [Preorder R] in
include hM hN hω hcarrier in
theorem image_is_name (a : internalNames M w) : ∃ b : internalNames N v, b.1.code v = (j ⟨a.1.code w,a.2⟩).1 := by
  obtain ⟨d,hd,ha,hf⟩ := exists_nameFamily hM hω w a.1 a.2
  let ρ : Bool → M := fun t => if t then ⟨_,m.carrier⟩ else ⟨d,hd⟩
  have hF := (j.map_formula (isNameFamily false true) ρ).2 ((realize_isNameFamily hM.transitive ρ false true).2 hf)
  have hF' : IsNameFamily (j ⟨d,hd⟩).1 (ZFSet.range v) :=
    hcarrier ▸ (realize_isNameFamily hN _ false true).1 hF
  let η : Bool → M := fun t => if t then ⟨d,hd⟩ else ⟨_,a.2⟩
  have ha' := (realize_isMem (j ∘ η) false true).1 ((j.map_formula _ η).2 ((realize_isMem η false true).2 ha))
  obtain ⟨b,hb⟩ := exists_code_of_nameFamily v hF' ha'
  have hb' : b.code v ∈ N := hb.symm ▸ ((j ∘ η) false).2
  exact ⟨⟨b,hb'⟩,hb⟩

end SetFormula.PosetIn
end
end Forcing
