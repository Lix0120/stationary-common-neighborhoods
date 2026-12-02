import StationaryPH.Forcing.Formula
import StationaryPH.Forcing.Seed
import Mathlib.ModelTheory.ElementaryMaps

namespace Forcing.SetFormula
open Set FirstOrder Extraction.InternalSets
universe u
noncomputable section
variable {A : Type} {W : Set ZFSet.{u}}

/-- A transitive class of sets. -/
def Transitive (W : Set ZFSet.{u}) : Prop := ∀ {x y : ZFSet.{u}}, y ∈ W → x ∈ y → x ∈ W

abbrev Fml (A : Type) := setLanguage.Formula A

def isMem (x y : A) : Fml A :=
  Language.Relations.formula₂ (L := setLanguage) MembershipSymbol.mem (.var x) (.var y)

def isEq (x y : A) : Fml A :=
  Language.Term.equal (L := setLanguage) (.var x) (.var y)

@[simp] theorem realize_isMem (ρ : A → W) (x y : A) : (isMem x y).Realize ρ ↔ (ρ x).1 ∈ (ρ y).1 := by
  rw [isMem,Language.Formula.realize_rel₂]; rfl

@[simp] theorem realize_isEq (ρ : A → W) (x y : A) : (isEq x y).Realize ρ ↔ (ρ x).1 = (ρ y).1 := by
  rw [isEq,Language.Formula.realize_equal]; exact Subtype.ext_iff

/-- A quantified variable and the inclusion of the free variables in its scope. -/
abbrev Body (A : Type) := (A → A ⊕ Unit) → A ⊕ Unit → Fml (A ⊕ Unit)

def allSets (P : Body A) : Fml A := (P Sum.inl (Sum.inr ())).iAlls Unit

def allIn (a : A) (P : Body A) : Fml A :=
  allSets (fun i x => (isMem x (i a)).imp (P i x))

def exIn (a : A) (P : Body A) : Fml A := (allIn a (fun i x => (P i x).not)).not

abbrev extend (ρ : A → W) (z : W) : A ⊕ Unit → W := Sum.elim ρ (fun _ => z)

theorem realize_allSets (ρ : A → W) (P : Body A) :
    (allSets P).Realize ρ ↔ ∀ z : W, (P Sum.inl (Sum.inr ())).Realize (extend ρ z) := by
  rw [allSets,Language.Formula.realize_iAlls]
  constructor
  · exact fun h z => h (fun _ => z)
  · intro h v
    have he : v = fun _ => v () := funext fun ⟨⟩ => rfl
    exact he ▸ h (v ())

theorem realize_allIn (hW : Transitive W) (ρ : A → W) (a : A) (P : Body A) :
    (allIn a P).Realize ρ ↔ ∀ (z : ZFSet.{u}) (hz : z ∈ (ρ a).1),
      (P Sum.inl (Sum.inr ())).Realize (extend ρ ⟨z,hW (ρ a).2 hz⟩) := by
  rw [allIn,realize_allSets]
  simp only [Language.Formula.realize_imp,realize_isMem,extend,Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun h z hz => h ⟨z,hW (ρ a).2 hz⟩ hz,fun h z hz => h z hz⟩

theorem realize_exIn (hW : Transitive W) (ρ : A → W) (a : A) (P : Body A) :
    (exIn a P).Realize ρ ↔ ∃ (z : ZFSet.{u}) (hz : z ∈ (ρ a).1),
      (P Sum.inl (Sum.inr ())).Realize (extend ρ ⟨z,hW (ρ a).2 hz⟩) := by
  simp only [exIn,Language.Formula.realize_not,realize_allIn hW,not_forall,not_not,exists_prop]

def isSubset (a b : A) : Fml A := allIn a fun i z => isMem z (i b)

theorem realize_isSubset (hW : Transitive W) (ρ : A → W) (a b : A) :
    (isSubset a b).Realize ρ ↔ (ρ a).1 ⊆ (ρ b).1 := by
  simp only [isSubset,realize_allIn hW,realize_isMem,extend,Sum.elim_inl,Sum.elim_inr]; rfl

def isSingleton (s a : A) : Fml A :=
  isMem a s ⊓ allIn s fun i z => isEq z (i a)

def isUnorderedPair (p a b : A) : Fml A :=
  isMem a p ⊓ isMem b p ⊓ allIn p fun i z => isEq z (i a) ⊔ isEq z (i b)

def isPair (p a b : A) : Fml A :=
  exIn p fun i s => isSingleton s (i a) ⊓
    exIn (i p) fun j d => isUnorderedPair d (j (i a)) (j (i b)) ⊓ isUnorderedPair (j (i p)) (j s) d

theorem realize_isSingleton (hW : Transitive W) (ρ : A → W) (s a : A) :
    (isSingleton s a).Realize ρ ↔ (ρ s).1 = {(ρ a).1} := by
  simp only [isSingleton,Language.Formula.realize_inf,realize_isMem,realize_allIn hW,
    realize_isEq,extend,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨ha,h⟩; apply ZFSet.ext; intro z
    rw [ZFSet.mem_singleton]; exact ⟨h z,fun he => he.symm ▸ ha⟩
  · intro he; rw [he]; simp

theorem realize_isUnorderedPair (hW : Transitive W) (ρ : A → W) (p a b : A) :
    (isUnorderedPair p a b).Realize ρ ↔ (ρ p).1 = ({(ρ a).1,(ρ b).1} : ZFSet) := by
  simp only [isUnorderedPair,Language.Formula.realize_inf,Language.Formula.realize_sup,realize_isMem,realize_allIn hW,
    realize_isEq,extend,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨⟨ha,hb⟩,h⟩; apply ZFSet.ext; intro z
    rw [ZFSet.mem_pair]; exact ⟨h z,fun he => he.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)⟩
  · intro he; rw [he]; simp

theorem realize_isPair (hW : Transitive W) (ρ : A → W) (p a b : A) :
    (isPair p a b).Realize ρ ↔ (ρ p).1 = ZFSet.pair (ρ a).1 (ρ b).1 := by
  simp only [isPair,realize_exIn hW,Language.Formula.realize_inf,realize_isSingleton hW,
    realize_isUnorderedPair hW,extend,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨_,_,rfl,_,_,rfl,h⟩; exact h
  · intro he; rw [he]
    exact ⟨_,ZFSet.mem_pair.2 (Or.inl rfl),rfl,_,ZFSet.mem_pair.2 (Or.inr rfl),rfl,rfl⟩

/-- Membership in the union of the section of r at x. -/
def memEval (z r x : A) : Fml A :=
  exIn r fun i p => exIn p fun j d => exIn d fun k b =>
    isPair (k (j p)) (k (j (i x))) b ⊓ isMem (k (j (i z))) b

theorem realize_memEval (hW : Transitive W) (ρ : A → W) (z r x : A) :
    (memEval z r x).Realize ρ ↔ (ρ z).1 ∈ valueAt (ρ r).1 (ρ x).1 := by
  simp only [memEval,realize_exIn hW,Language.Formula.realize_inf,realize_isPair hW,
    realize_isMem,extend,Sum.elim_inl,Sum.elim_inr,valueAt,ZFSet.mem_sUnion,mem_sectionAt]
  constructor
  · rintro ⟨p,hp,d,hd,b,hb,he,hz⟩
    exact ⟨b,he ▸ hp,hz⟩
  · rintro ⟨b,hpair,hb⟩
    exact ⟨_,hpair,_,ZFSet.mem_pair.2 (Or.inr rfl),b,ZFSet.mem_pair.2 (Or.inr rfl),rfl,hb⟩

private theorem trans_valueAt (hW : Transitive W) {z r x : ZFSet.{u}} (hr : r ∈ W)
    (hz : z ∈ valueAt r x) : z ∈ W := by
  obtain ⟨b,hb,hz⟩ := ZFSet.mem_sUnion.1 hz
  have hp := hW hr (mem_sectionAt.1 hb)
  have hd := hW hp (ZFSet.mem_pair.2 (Or.inr rfl) : ({x,b} : ZFSet) ∈ ZFSet.pair x b)
  exact hW (hW hd (ZFSet.mem_pair.2 (Or.inr rfl))) hz

theorem ext_on {a b : ZFSet.{u}} (ha : ∀ z ∈ a, z ∈ W)
    (hb : ∀ z ∈ b, z ∈ W) (h : ∀ z : W, z.1 ∈ a ↔ z.1 ∈ b) : a = b := by
  apply ZFSet.ext; intro z
  exact ⟨fun hz => (h ⟨z,ha z hz⟩).1 hz, fun hz => (h ⟨z,hb z hz⟩).2 hz⟩

def isValue (y r x : A) : Fml A :=
  allSets fun i z => (isMem z (i y)).iff ((memEval (0 : Fin 3) 1 2).relabel ![z,i r,i x])

set_option maxHeartbeats 1700000 in
theorem realize_isValue (hW : Transitive W) (ρ : A → W) (y r x : A) :
    (isValue y r x).Realize ρ ↔ (ρ y).1 = valueAt (ρ r).1 (ρ x).1 := by
  simp only [isValue,realize_allSets,Language.Formula.realize_iff,Language.Formula.realize_relabel,realize_isMem,realize_memEval hW,
    extend,Sum.elim_inl,Sum.elim_inr]
  change (∀ z : W, z.1 ∈ (ρ y).1 ↔ z.1 ∈ valueAt (ρ r).1 (ρ x).1) ↔ _
  exact ⟨ext_on (fun _ h => hW (ρ y).2 h) (fun _ => trans_valueAt hW (ρ r).2),fun h _ => h ▸ Iff.rfl⟩

def memUnionAlong (z d r : A) : Fml A := exIn d fun i x => memEval (i z) (i r) x

theorem realize_memUnionAlong (hW : Transitive W) (ρ : A → W) (z d r : A) :
    (memUnionAlong z d r).Realize ρ ↔ (ρ z).1 ∈ unionAlong (ρ d).1 (ρ r).1 := by
  simp only [memUnionAlong,realize_exIn hW,realize_memEval hW,extend,Sum.elim_inl,Sum.elim_inr,mem_unionAlong,exists_prop]

def memDiagonal (z d r : A) : Fml A := isMem z d ⊓ exIn z fun i x => memEval (i z) (i r) x

theorem realize_memDiagonal (hW : Transitive W) (ρ : A → W) (z d r : A) :
    (memDiagonal z d r).Realize ρ ↔ (ρ z).1 ∈ diagonalAlong (ρ d).1 (ρ r).1 := by
  simp only [memDiagonal,Language.Formula.realize_inf,realize_isMem,realize_exIn hW,
    realize_memEval hW,extend,Sum.elim_inl,Sum.elim_inr,mem_diagonalAlong,exists_prop]

def memPreimage (z d r a : A) : Fml A := isMem z d ⊓ exIn a fun i y => isValue y (i r) (i z)

theorem realize_memPreimage (hW : Transitive W) (ρ : A → W) (z d r a : A) :
    (memPreimage z d r a).Realize ρ ↔ (ρ z).1 ∈ preimageAlong (ρ d).1 (ρ r).1 (ρ a).1 := by
  simp only [memPreimage,Language.Formula.realize_inf,realize_isMem,realize_exIn hW,
    realize_isValue hW,extend,Sum.elim_inl,Sum.elim_inr,mem_preimageAlong]
  simp

def isClosed (c k : A) : Fml A :=
  allIn k fun i d =>
    (exIn d fun _ _ => ⊤).imp
      ((allIn d fun j a => exIn (j (i c)) fun t b => isMem b (t (j d)) ⊓ isMem (t a) b).imp
        (isMem d (i c)))

theorem realize_isClosed (hW : Transitive W) (ρ : A → W) (c k : A) :
    (isClosed c k).Realize ρ ↔ OrdinalClosed (ρ c).1 (ρ k).1 := by
  simp only [isClosed,realize_allIn hW,Language.Formula.realize_imp,Language.Formula.realize_inf,
    realize_exIn hW,Language.Formula.realize_top,realize_isMem,extend,Sum.elim_inl,Sum.elim_inr,exists_prop,
    and_true,OrdinalClosed,ZFSet.Nonempty]
  rfl

end
end Forcing.SetFormula
