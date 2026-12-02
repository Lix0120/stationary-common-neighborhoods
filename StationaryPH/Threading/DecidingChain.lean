import StationaryPH.Threading.Decision

namespace Threading

open Set Cardinal Extraction
universe u v
variable {κ : Cardinal.{u}} {A : Type v} [AddCommGroup A]
private abbrev K (κ : Cardinal) := κ.ord.toType

/-- The recursion interleaves the cutoffs eᵢ with larger conditions deciding every row through eᵢ. -/
theorem GraphName.deciding_paired_chain (g : GraphName κ A) (hκ : κ.IsRegular) (hu : ℵ₀ < κ)
    (p₀ : Approx (K κ) A)
    (total : ∀ p ≤ p₀, ∀ (a : K κ) (x : Iio a), ∃ q ≤ p, ∃ c, g.Forces q ⟨a,x,c⟩)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] (hI : #I < κ) :
    ∃ (e : I ↪o K κ) (t : I → Paired (K κ) A), Antitone t ∧ (∀ i, (t i).condition ≤ p₀) ∧
      (∀ i, e i ≤ (t i).condition.height) ∧ (∀ i j, i < j → (t i).condition.height < e j) ∧
      ∀ i, ∀ a : Iic (e i), ∃ f, g.Decides (t i).condition a.val f := by
  classical
  letI := Cardinal.noMaxOrder hu.le
  obtain ⟨d₀,hd₀⟩ := Paired.projection_onto p₀
  let B := Iic d₀
  letI : Nonempty B := ⟨⟨d₀,show d₀ ≤ d₀ from le_rfl⟩⟩
  have closed := Descent.closedBelow_cone d₀ (Paired.closedBelow hκ)
  let lb (i : I) (f : Iio i → B × K κ) :=
    if h : ∃ q : B, ∀ j, q ≤ (f j).1 then h.choose else Classical.arbitrary B
  have step (d : B) : ∃ z : B × K κ, z.1 ≤ d ∧ d.val.condition.height < z.2 ∧
      z.2 ≤ z.1.val.condition.height ∧ ∀ a : Iic z.2, ∃ f, g.Decides z.1.val.condition a.val f := by
    obtain ⟨η,hη⟩ := exists_gt d.val.condition.height
    obtain ⟨s,hs,hse⟩ := d.val.condition.unbounded_heights η
    obtain ⟨p,hp,hpη⟩ := g.decide_through hκ hu p₀ total s (hs.trans (hd₀ ▸ d.prop.condition)) η
    obtain ⟨t,ht,he⟩ := d.val.projection_lift p (hp.trans hs)
    exact ⟨(⟨t,ht.trans d.prop⟩,η),ht,hη,hse.trans (he ▸ hp.height),he ▸ hpη⟩
  let f : I → B × K κ := wellFounded_lt.fix fun i prev => (step (lb i (fun j => prev j.val j.prop))).choose
  have he (i : I) : (f i).1 ≤ lb i (fun j => f j.val) ∧ (lb i (fun j => f j.val)).val.condition.height < (f i).2 ∧
      (f i).2 ≤ (f i).1.val.condition.height ∧ ∀ a : Iic (f i).2, ∃ r, g.Decides (f i).1.val.condition a.val r := by
    have h := (step (lb i (fun j => f j.val))).choose_spec
    rwa [show (f i) = _ from WellFounded.fix_eq _ _ _]
  have low (i : I) : ∀ j < i, lb i (fun k => f k.val) ≤ (f j).1 := by
    induction i using (wellFounded_lt (α := I)).induction with
    | h i ih =>
      have dec : Antitone (fun j : Iio i => (f j.val).1) := by
        intro j k hjk
        rcases lt_or_eq_of_le hjk with h | rfl
        · exact (he k.val).1.trans (ih k.val k.prop j.val h)
        · rfl
      have h := Descent.lower_of_lt_closed closed ((mk_set_le (Iio i)).trans_lt hI) _ dec
      intro j hj
      dsimp only [lb]
      split
      · rename_i hex
        exact hex.choose_spec ⟨j,hj⟩
      · contradiction
  have gap (i j : I) (h : i < j) : (f i).1.val.condition.height < (f j).2 :=
    (low j i h).condition.height.trans_lt (he j).2.1
  have mono : StrictMono (fun i => (f i).2) := fun i j h => (he i).2.2.1.trans_lt (gap i j h)
  refine ⟨OrderEmbedding.ofStrictMono _ mono,fun i => (f i).1.val,?_,fun i => hd₀ ▸ (f i).1.prop.condition,
    fun i => (he i).2.2.1,gap,fun i => (he i).2.2.2⟩
  intro i j hij
  rcases lt_or_eq_of_le hij with h | rfl
  · exact (he j).1.trans (low j i h)
  · rfl

theorem GraphName.deciding_chain (g : GraphName κ A) (hκ : κ.IsRegular) (hu : ℵ₀ < κ)
    (p₀ : Approx (K κ) A)
    (total : ∀ p ≤ p₀, ∀ (a : K κ) (x : Iio a), ∃ q ≤ p, ∃ c, g.Forces q ⟨a,x,c⟩)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] (hI : #I < κ) :
    ∃ (e : I ↪o K κ) (t : I → Approx (K κ) A), Antitone t ∧ (∀ i, t i ≤ p₀) ∧
      (∀ i, e i ≤ (t i).height) ∧ (∀ i j, i < j → (t i).height < e j) ∧
      ∀ i, ∀ a : Iic (e i), ∃ f, g.Decides (t i) a.val f := by
  obtain ⟨e,t,ht,hp,he,hg,hr⟩ := g.deciding_paired_chain hκ hu p₀ total I hI
  exact ⟨e,fun i => (t i).condition,fun _ _ h => (ht h).condition,hp,he,hg,hr⟩

end Threading
