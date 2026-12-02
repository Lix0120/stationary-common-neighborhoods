import StationaryPH.Iteration.Validity

namespace Threading.Material
open Set Forcing Forcing.SetFormula Extraction.InternalSets
universe u
noncomputable section
variable {K A : Type u} [LinearOrder K] [WellFoundedLT K] [AddCommGroup A]
variable (c : A ↪ ZFSet.{u})
private abbrev ord := ordinalValue (K := K)

def groupSub := graph (prodCode c c) (fun t => c (t.1 - t.2))

private theorem in_sub (z x y : A) : ZFSet.pair (ZFSet.pair (c z) (c x)) (c y) ∈ groupSub c ↔ z - x = y := by
  rw [groupSub,pair_mem_graph]
  refine ⟨fun ⟨t,h,h'⟩ => ?_,fun h => ⟨(z,x),rfl,congrArg c h⟩⟩
  have ht : t = (z,x) := prodCode_injective c.injective c.injective h
  subst t; exact c.injective h'

private theorem disjoint_tags (a b x y z : ZFSet.{u}) : mark a ≠ tag b x y z := by
  intro h
  have he := (ZFSet.pair_inj.1 h).1
  have hn : ({b} : ZFSet) ∈ ZFSet.pair b x := ZFSet.mem_pair.2 (Or.inl rfl)
  rw [← he] at hn
  exact ZFSet.not_mem_empty _ hn

def entryCoding : K ⊕ TwoEntry K A ↪ ZFSet.{u} where
  toFun := Sum.elim (fun a => mark (ord a)) (fun t => tag (ord t.a) (ord t.b) (ord t.x.1) (c t.value))
  inj' := by
    rintro (a | ⟨a,b,h,⟨x,hx⟩,y⟩) (a' | ⟨a',b',h',⟨x',hx'⟩,y'⟩) eq
    · exact congrArg Sum.inl (ordinalValue_injective (ZFSet.pair_inj.1 eq).2)
    · exact (disjoint_tags _ _ _ _ _ eq).elim
    · exact (disjoint_tags _ _ _ _ _ eq.symm).elim
    · obtain ⟨he,hv⟩ := ZFSet.pair_inj.1 eq
      obtain ⟨ha,hb⟩ := ZFSet.pair_inj.1 he
      obtain ⟨hx,hy⟩ := ZFSet.pair_inj.1 hv
      obtain rfl := ordinalValue_injective ha
      obtain rfl := ordinalValue_injective hb
      obtain rfl := ordinalValue_injective hx
      obtain rfl := c.injective hy
      rfl

def Reads (s : ZFSet.{u}) {h : K} (φ : Two (Iic h) A) := ∀ (a b : Iic h) (hab : a.1 < b.1) (x : Iio a.1) (z : A),
  tag (ord a.1) (ord b.1) (ord x.1) (c z) ∈ s ↔ φ a b hab x = z

theorem reads_code (p : Approx K A) : Reads c (p.code (entryCoding c)) p.rows := by
  intro a b hab x z
  let i : TwoEntry K A := ⟨a.1,b.1,hab,x,z⟩
  have h := val_mem_subsetCode (entryCoding (K := K) c).injective (a := .inr i) (S := p.entries)
  exact h.trans ⟨fun H => H.choose_spec,fun H => ⟨b.2,H⟩⟩

theorem coherent_iff {h : K} (φ : Two (Iic h) A) (s : ZFSet.{u}) (r : Reads c s φ) :
    Coherent s (ZFSet.range (ord (K := K))) (ord h) (ZFSet.range c) (groupSub c) ↔ TwoCoherent φ := by
  have equation (a b d : Iic h) (hab : a.1 < b.1) (hbd : b.1 < d.1) (x : Iio a.1) :
      Equation s (ord a.1) (ord b.1) (ord d.1) (ord x.1) (ZFSet.range c) (groupSub c) ↔
      φ a d (hab.trans hbd) x = res hab.le (φ b d hbd) x + φ a b hab x := by
    let x' : Iio b.1 := ⟨x.1,x.2.trans hab⟩
    constructor
    · intro H
      have he := H (c (φ a b hab x)) (ZFSet.mem_range.2 ⟨_,rfl⟩) (c (φ b d hbd x')) (ZFSet.mem_range.2 ⟨_,rfl⟩)
        (c (φ a d (hab.trans hbd) x)) (ZFSet.mem_range.2 ⟨_,rfl⟩)
        ⟨⟨(r a b hab x _).2 rfl,(r b d hbd x' _).2 rfl⟩,(r a d _ x _).2 rfl⟩
      exact sub_eq_iff_eq_add.mp ((in_sub c _ _ _).1 he)
    · intro H y hy z hz t ht ⟨⟨hab',hbd'⟩,had'⟩
      obtain ⟨y,rfl⟩ := ZFSet.mem_range.1 hy
      obtain ⟨z,rfl⟩ := ZFSet.mem_range.1 hz
      obtain ⟨t,rfl⟩ := ZFSet.mem_range.1 ht
      rw [← (r a b hab x y).1 hab',← (r b d hbd x' z).1 hbd',← (r a d (hab.trans hbd) x t).1 had',in_sub]
      exact sub_eq_iff_eq_add.mpr H
  have small (a b d : Iic h) (hab : a.1 < b.1) (hbd : b.1 < d.1) :
      {x | x ∈ ord a.1 ∧ ¬ Equation s (ord a.1) (ord b.1) (ord d.1) x (ZFSet.range c) (groupSub c)}.Finite ↔
      rowClass (φ a d (hab.trans hbd)) = rowClass (res hab.le (φ b d hbd)) + rowClass (φ a b hab) := by
    let bad := {x : Iio a.1 | φ a d (hab.trans hbd) x ≠ (res hab.le (φ b d hbd) + φ a b hab) x}
    let f (x : Iio a.1) := ord x.1
    have eq : {x | x ∈ ord a.1 ∧ ¬ Equation s (ord a.1) (ord b.1) (ord d.1) x (ZFSet.range c) (groupSub c)} = f '' bad := by
      ext v; constructor
      · rintro ⟨hv,he⟩
        obtain ⟨x,hx,rfl⟩ := mem_ordinalValue_iff.1 hv
        exact ⟨⟨x,hx⟩,fun h => he ((equation a b d hab hbd ⟨x,hx⟩).2 h),rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨ordinalValue_mem.2 x.2,fun he => hx ((equation a b d hab hbd x).1 he)⟩
    have hf : Function.Injective f := ordinalValue_injective.comp Subtype.val_injective
    rw [eq,finite_image_iff hf.injOn,← rowClass_add,rowClass_eq_iff]
  constructor
  · intro H a b d hab hbd
    exact (small a b d hab hbd).1 (H (ord d.1) (ZFSet.mem_range.2 ⟨_,rfl⟩) (d.2.lt_or_eq.imp ordinalValue_mem.2 (congrArg ord))
      (ord b.1) (ordinalValue_mem.2 hbd) (ord a.1) (ordinalValue_mem.2 hab))
  · intro H d hd hh b hb a ha
    obtain ⟨d,rfl⟩ := ZFSet.mem_range.1 hd
    have hd' : d ≤ h := hh.elim (fun q => (ordinalValue_mem.1 q).le) (fun q => (ordinalValue_injective q).le)
    obtain ⟨b,hbd,rfl⟩ := mem_ordinalValue_iff.1 hb
    obtain ⟨a,hab,rfl⟩ := mem_ordinalValue_iff.1 ha
    exact (small ⟨a,(hab.trans hbd).le.trans hd'⟩ ⟨b,hbd.le.trans hd'⟩ ⟨d,hd'⟩ hab hbd).2 (H _ _ _ hab hbd)

end
end Threading.Material
