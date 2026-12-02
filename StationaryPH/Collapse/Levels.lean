import StationaryPH.Collapse.Conditions
import StationaryPH.Threading.Cardinal
import StationaryPH.Threading.Separative

namespace Threading.Paired
open Set
universe u
variable {K A : Type u} [LinearOrder K] [AddCommGroup A]

def cut (p : Paired K A) {b : K} (hb : b ≤ p.condition.height) : Paired K A :=
  ⟨⟨b,restrictTwo (Iic_subset_Iic.mpr hb) p.condition.rows,fun _ _ _ hab hbc => p.condition.coherent _ _ _ hab hbc⟩,
    restrictOne (Iic_subset_Iic.mpr hb) p.rows,fun _ _ hab => p.thread _ _ hab⟩

theorem le_cut (p : Paired K A) {b : K} (hb : b ≤ p.condition.height) : p ≤ p.cut hb :=
  ⟨⟨hb,fun _ _ _ => rfl⟩,fun _ => rfl⟩

theorem cut_eq_of_le {p q : Paired K A} (hp : p ≤ q) : p.cut hp.condition.height = q := by
  apply le_antisymm
  · exact ⟨⟨le_rfl,hp.condition.rows⟩,hp.rows⟩
  · exact ⟨⟨le_rfl,fun a b h => (hp.condition.rows a b h).symm⟩,fun a => (hp.rows a).symm⟩

theorem cut_self (p : Paired K A) {a : K} (h : a = p.condition.height) : p.cut h.le = p := by
  subst a
  exact cut_eq_of_le (le_refl p)

theorem cut_comp (p : Paired K A) {a b : K} (h : a ≤ b) (h' : b ≤ p.condition.height) :
    (p.cut h').cut h = p.cut (h.trans h') := rfl

end Threading.Paired

namespace Collapse

open Set Cardinal Threading
universe u
variable {μ κ : Cardinal.{u}} {A : Type u} [AddCommGroup A]
private abbrev I (μ : Cardinal) := μ.ord.toType
private abbrev K (κ : Cardinal) := κ.ord.toType

variable (hμ : ℵ₀ ≤ μ) (hκ : κ.IsRegular) (hm : μ ≤ κ)

include hμ hκ hm in
private theorem bounded {a : I μ} (s : Iic a → K κ) : ∃ b, ∀ x, s x ≤ b := by
  obtain ⟨b,hb⟩ := Extraction.exists_strict_bound hκ ((mk_range_le (f := s)).trans_lt ((small_Iic hμ a).trans_le hm))
  exact ⟨b,fun x => (hb _ ⟨x,rfl⟩).le⟩

/-- The height in D prescribed by a collapse sequence. -/
noncomputable def heightOf {a : I μ} (s : Iic a → K κ) :=
  wellFounded_lt.min {b | ∀ x, s x ≤ b} (bounded hμ hκ hm s)

theorem le_heightOf {a : I μ} (s : Iic a → K κ) (x : Iic a) : s x ≤ heightOf hμ hκ hm s :=
  (wellFounded_lt.min_mem {b | ∀ x, s x ≤ b} (bounded hμ hκ hm s)) x

theorem heightOf_cut {a b : I μ} (h : a ≤ b) (s : Iic b → K κ) :
    heightOf hμ hκ hm (Tree.cutSeq h s) ≤ heightOf hμ hκ hm s :=
  le_of_not_gt (wellFounded_lt.not_lt_min _ _ (fun x => le_heightOf hμ hκ hm s ⟨x.val,x.prop.trans h⟩))

/-- A node at level a consists of a collapse sequence and an equal-height pair. -/
structure Level (a : I μ) where
  seq : Iic a → K κ
  pair : Paired (K κ) A
  eq_height : pair.condition.height = heightOf hμ hκ hm seq

namespace Level
variable {hμ hκ hm}
theorem ext {a : I μ} {p q : Level (A := A) hμ hκ hm a} (hs : p.seq = q.seq) (hd : p.pair = q.pair) : p = q := by
  cases p; cases q; congr

noncomputable def cut {a b : I μ} (h : a ≤ b) (p : Level (A := A) hμ hκ hm b) : Level (A := A) hμ hκ hm a :=
  ⟨Tree.cutSeq h p.seq,p.pair.cut ((heightOf_cut hμ hκ hm h p.seq).trans_eq p.eq_height.symm),rfl⟩

end Level

noncomputable def levels : Tree (I μ) where
  Node a := Level (A := A) hμ hκ hm a
  res := Level.cut
  refl p := Level.ext rfl (Paired.cut_self p.pair p.eq_height.symm)
  comp _ _ _ := rfl

end Collapse
