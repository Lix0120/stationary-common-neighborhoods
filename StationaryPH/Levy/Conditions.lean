import StationaryPH.Levy.Size
import StationaryPH.Forcing.SetOperations

namespace Levy
open Set Cardinal FirstOrder Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {M : Set ZFSet.{u}} {ν : Cardinal.{u}}

def tag (a i b : ZFSet.{u}) := ZFSet.pair (ZFSet.pair a i) b

def Functional (p : ZFSet.{u}) := ∀ k x y, ZFSet.pair k x ∈ p → ZFSet.pair k y ∈ p → x = y

/-- A condition on [l,h) × ν. Each value at (a,i) is in a. -/
structure Valid (ν : Cardinal.{u}) (l h p : ZFSet.{u}) : Prop where
  small : size p < ν
  entry : ∀ z ∈ p, ∃ a ∈ h, a ∉ l ∧ ∃ i ∈ ordinalSet ν, ∃ b ∈ a, z = tag a i b
  functional : Functional p

private def tagF {α : Type} (z a i b : α) : Fml α :=
  exSets fun j k => isPair k (j a) (j i) ⊓ isPair (j z) k (j b)

private theorem realize_tagF (modM : ZFCMinus M) {α : Type} (ρ : α → M) (z a i b : α) :
    (tagF z a i b).Realize ρ ↔ (ρ z).1 = tag (ρ a).1 (ρ i).1 (ρ b).1 := by
  simp only [tagF,realize_exSets,Language.Formula.realize_inf,realize_isPair modM.transitive,extend,Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun ⟨k,hk,he⟩ => he.trans (congrArg (fun x => ZFSet.pair x (ρ b).1) hk),
    fun h => ⟨⟨_,modM.pairCode_mem (ρ a).2 (ρ i).2⟩,rfl,h⟩⟩

def functionF {α : Type} (p : α) : Fml α :=
  allSets fun i k => allSets fun j x => allSets fun n y =>
    (hasEdge (n (j (i p))) (n (j k)) (n x)).imp ((hasEdge (n (j (i p))) (n (j k)) y).imp (isEq (n x) y))

theorem realize_functionF (modM : ZFCMinus M) {α : Type} (ρ : α → M) (p : α) :
    (functionF p).Realize ρ ↔ Functional (ρ p).1 := by
  simp only [functionF,realize_allSets,Language.Formula.realize_imp,realize_hasEdge modM.transitive,realize_isEq,extend,
    Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun H k x y hx hy => H ⟨k,(coordinates_mem modM.transitive (ρ p).2 hx).1⟩
    ⟨x,(coordinates_mem modM.transitive (ρ p).2 hx).2⟩ ⟨y,(coordinates_mem modM.transitive (ρ p).2 hy).2⟩ hx hy,
    fun H k x y => H k.1 x.1 y.1⟩

def validF {α : Type} (d l h p : α) : Fml α :=
  sizeLTF p d ⊓ functionF p ⊓ allIn p fun i z => exIn (i h) fun j a =>
    (isMem a (j (i l))).not ⊓ exIn (j (i d)) fun k ξ => exIn (k a) fun m b => tagF (m (k (j z))) (m (k a)) (m ξ) b

theorem realize_validF (modM : ZFCMinus M) {α : Type} (ρ : α → M) (d l h p : α) (hd : (ρ d).1 = ordinalSet ν) :
    (validF d l h p).Realize ρ ↔ Valid ν (ρ l).1 (ρ h).1 (ρ p).1 := by
  simp only [validF,Language.Formula.realize_inf,realize_sizeLTF modM ρ p d hd,realize_functionF modM,realize_allIn modM.transitive,
    realize_exIn modM.transitive,Language.Formula.realize_not,realize_isMem,realize_tagF modM,extend,
    Sum.elim_inl,Sum.elim_inr,hd,exists_prop]
  exact ⟨fun ⟨⟨hs,hf⟩,he⟩ => ⟨hs,he,hf⟩,fun h => ⟨⟨h.small,h.functional⟩,h.entry⟩⟩

theorem Valid.subset {l h p r : ZFSet.{u}} (hp : Valid ν l h p) (hr : r ⊆ p) : Valid ν l h r :=
  ⟨(size_mono hr).trans_lt hp.small,fun z hz => hp.entry z (hr hz),fun _ _ _ hx hy => hp.functional _ _ _ (hr hx) (hr hy)⟩

theorem size_union_le (x y : ZFSet.{u}) : size (x ∪ y) ≤ size x + size y := by
  let f := Sum.elim (groundElement x) (groundElement y)
  have eqn : x ∪ y = ZFSet.range f := by
    apply ZFSet.ext; intro z; rw [ZFSet.mem_union,ZFSet.mem_range]
    constructor
    · rintro (h|h)
      · exact ⟨Sum.inl (equivShrink x.toSet ⟨z,h⟩),by simp [f,groundElement]⟩
      · exact ⟨Sum.inr (equivShrink y.toSet ⟨z,h⟩),by simp [f,groundElement]⟩
    · rintro ⟨i|i,rfl⟩
      · exact Or.inl ((equivShrink x.toSet).symm i).2
      · exact Or.inr ((equivShrink y.toSet).symm i).2
  rw [eqn]; simpa only [mk_sum,lift_id] using card_range_le f

/-- The cut at m of the set of allowed triples. -/
def block (ν : Cardinal.{u}) (m h : ZFSet.{u}) := ZFSet.prod (ZFSet.prod m (ordinalSet ν)) h

theorem tag_mem_block {a i b m h : ZFSet.{u}} (hi : i ∈ ordinalSet ν) (hb : b ∈ h) :
    tag a i b ∈ block ν m h ↔ a ∈ m := by
  simp only [tag,block,ZFSet.pair_mem_prod,hi,hb,and_true]

theorem Valid.split {l m h p : ZFSet.{u}} (hp : Valid ν l h p) (hh : h.IsTransitive) :
    Valid ν l m (p ∩ block ν m h) ∧ Valid ν m h (p \ block ν m h) := by
  have hl := hp.subset (fun _ hz => (ZFSet.mem_inter.1 hz).1 : p ∩ block ν m h ⊆ p)
  have hr := hp.subset (fun _ hz => (ZFSet.mem_diff.1 hz).1 : p \ block ν m h ⊆ p)
  refine ⟨⟨hl.small,?_,hl.functional⟩,⟨hr.small,?_,hr.functional⟩⟩
  · intro z hz
    obtain ⟨a,ha,hal,i,hi,b,hb,rfl⟩ := hl.entry z hz
    exact ⟨a,(tag_mem_block hi (hh a ha hb)).1 (ZFSet.mem_inter.1 hz).2,hal,i,hi,b,hb,rfl⟩
  · intro z hz
    obtain ⟨a,ha,_,i,hi,b,hb,rfl⟩ := hr.entry z hz
    exact ⟨a,ha,fun h => (ZFSet.mem_diff.1 hz).2 ((tag_mem_block hi (hh a ha hb)).2 h),i,hi,b,hb,rfl⟩

theorem Valid.union {l m h p q : ZFSet.{u}} (hν : ℵ₀ ≤ ν) (hlm : l ⊆ m) (hmh : m ⊆ h)
    (hp : Valid ν l m p) (hq : Valid ν m h q) : Valid ν l h (p ∪ q) := by
  have disj {k x y} (hx : ZFSet.pair k x ∈ p) (hy : ZFSet.pair k y ∈ q) : False := by
    obtain ⟨a,ha,_,i,_,_,_,he⟩ := hp.entry _ hx
    obtain ⟨b,_,hb,j,_,_,_,hf⟩ := hq.entry _ hy
    exact hb ((ZFSet.pair_inj.1 ((ZFSet.pair_inj.1 he).1.symm.trans (ZFSet.pair_inj.1 hf).1)).1 ▸ ha)
  refine ⟨(size_union_le p q).trans_lt (add_lt_of_lt hν hp.small hq.small),?_,?_⟩
  · intro z hz
    rcases ZFSet.mem_union.1 hz with hz|hz
    · obtain ⟨a,ha,ht,H⟩ := hp.entry _ hz; exact ⟨a,hmh ha,ht,H⟩
    · obtain ⟨a,ha,ht,H⟩ := hq.entry _ hz; exact ⟨a,ha,fun h => ht (hlm h),H⟩
  · intro k x y hx hy
    rcases ZFSet.mem_union.1 hx with hx|hx <;> rcases ZFSet.mem_union.1 hy with hy|hy
    · exact hp.functional _ _ _ hx hy
    · exact (disj hx hy).elim
    · exact (disj hy hx).elim
    · exact hq.functional _ _ _ hx hy

end
end Levy
