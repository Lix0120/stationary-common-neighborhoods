import StationaryPH.Threading.DecidingChain
import StationaryPH.Threading.OmegaOne

namespace Threading

open Set Cardinal Extraction
open scoped Cardinal
universe u v
variable {κ : Cardinal.{u}} {A : Type v} [AddCommGroup A] [Nontrivial A]
private abbrev K (κ : Cardinal) := κ.ord.toType

/-- For every name for a total one-family, a dense set decides two rows at which the
name fails the trivializing equation for the generic two-family. -/
theorem GraphName.exists_violation (g : GraphName κ A) (hκ : κ.IsRegular) (hu : ℵ₁ < κ)
    (p₀ : Approx (K κ) A)
    (total : ∀ p ≤ p₀, ∀ (a : K κ) (x : Iio a), ∃ q ≤ p, ∃ c, g.Forces q ⟨a,x,c⟩) :
    ∃ q ≤ p₀, ∃ (a b : Iic q.height) (hab : a.val < b.val) (f : Row a.val A) (r : Row b.val A),
      g.Decides q a.val f ∧ g.Decides q b.val r ∧
        rowClass (q.rows a b hab) ≠ rowClass (res hab.le r) - rowClass f := by
  classical
  by_contra bad
  have sound (q : Approx (K κ) A) (hq : q ≤ p₀) (a b : Iic q.height) (hab : a.val < b.val)
      (f : Row a.val A) (r : Row b.val A) (hf : g.Decides q a.val f) (hr : g.Decides q b.val r) :
      rowClass (q.rows a b hab) = rowClass (res hab.le r) - rowClass f := by
    by_contra h
    exact bad ⟨q,hq,a,b,hab,f,r,hf,hr,h⟩
  let I := (ℵ₁ : Cardinal.{u}).ord.toType
  have hI : #I < κ := (mk_ord_toType _).trans_lt hu
  letI : NoMaxOrder I := Cardinal.noMaxOrder aleph0_lt_aleph_one.le
  have hu₀ := aleph0_lt_aleph_one.trans hu
  obtain ⟨e,t,dec,base,cut,gap,reads⟩ := g.deciding_chain hκ hu₀ p₀ total I hI
  let S := {x : K κ | ∀ i, e i < x}
  have hS : S.Nonempty := by
    obtain ⟨x,hx⟩ := exists_strict_bound hκ ((mk_range_le (f := e)).trans_lt hI)
    exact ⟨x,fun i => hx _ ⟨i,rfl⟩⟩
  let δ := wellFounded_lt.min S hS
  have below : ∀ i, e i < δ := wellFounded_lt.min_mem S hS
  have high (i : I) : (t i).height < δ := by
    obtain ⟨j,hj⟩ := exists_gt i
    exact (gap i j hj).trans (below j)
  have covers (a : Iio δ) : ∃ i, a.val ≤ e i := by
    by_contra! h
    exact wellFounded_lt.not_lt_min _ _ (show a.val ∈ S from h) a.prop
  obtain ⟨v₀,hv₀,hn₀⟩ := exists_nontrivial_omegaOne.{u,v} (A := A)
  obtain ⟨v,hv,hn⟩ := nontrivial_of_cofinal e below covers v₀ hv₀ hn₀
  let i (a : Iio δ) := (covers a).choose
  have top (a : Iio δ) : a.val ≤ (t (i a)).height := (covers a).choose_spec.trans (cut _)
  let ψ (a : Iio δ) := (reads (i a) ⟨a.val,(covers a).choose_spec⟩).choose
  have hψ (a : Iio δ) : g.Decides (t (i a)) a.val (ψ a) := (reads (i a) ⟨a.val,(covers a).choose_spec⟩).choose_spec
  let φ : Two (Iio δ) A := fun a b hab =>
    (t (i b)).rows ⟨a.val,hab.le.trans (top b)⟩ ⟨b.val,top b⟩ hab
  have agree (a b : Iio δ) (hab : a.val < b.val) (j : I) (hb : b.val ≤ (t j).height) :
      φ a b hab = (t j).rows ⟨a.val,hab.le.trans hb⟩ ⟨b.val,hb⟩ hab := by
    rcases le_total (i b) j with h | h
    · exact ((dec h).rows ⟨a.val,hab.le.trans (top b)⟩ ⟨b.val,top b⟩ hab).symm
    · exact (dec h).rows ⟨a.val,hab.le.trans hb⟩ ⟨b.val,hb⟩ hab
  have thread : Trivializes φ ψ := by
    intro a b hab
    let j := max (i a) (i b)
    have h₁ : t j ≤ t (i a) := dec (le_max_left _ _)
    have h₂ : t j ≤ t (i b) := dec (le_max_right _ _)
    let hb := (top b).trans h₂.height
    rw [agree a b hab j hb]
    exact sound _ (base j) _ _ hab _ _ (g.decides_mono h₁ (hψ a)) (g.decides_mono h₂ (hψ b))
  let χ (a : Iio δ) := ψ a - v a
  have hχ : Trivializes φ χ := by
    intro a b hab
    rw [thread a b hab]
    change _ = (rowClass (res hab.le (ψ b)) - rowClass (res hab.le (v b))) - (rowClass (ψ a) - rowClass (v a))
    rw [hv a b hab]
    abel
  let q : Approx (K κ) A := ⟨δ,addLast φ χ,(addLast_coherent_iff φ thread.coherent χ).mpr hχ⟩
  have ext (j : I) : q ≤ t j := by
    refine ⟨(high j).le,fun a b hab => ?_⟩
    have hb := b.prop.trans_lt (high j)
    have h := agree ⟨a.val,hab.trans hb⟩ ⟨b.val,hb⟩ hab j b.prop
    simpa only [q,addLast,dif_pos hb] using h
  haveI : Nonempty I := Cardinal.mk_ne_zero_iff.mp ((aleph0_pos.trans aleph0_lt_aleph_one).trans_eq (mk_ord_toType _).symm).ne'
  have hq₀ := (ext (Classical.arbitrary I)).trans (base _)
  obtain ⟨s,hs,hr⟩ := g.decide_through hκ hu₀ p₀ total q hq₀ δ
  obtain ⟨r,hr⟩ := hr ⟨δ,show δ ≤ δ from le_rfl⟩
  let f (x : K κ) := if hx : x < δ then r ⟨x,hx⟩ else 0
  apply hn f
  intro a
  have ha : a.val < δ := a.prop
  have hδ : δ ≤ s.height := hs.height
  let y : Iic s.height := ⟨δ,hδ⟩
  let x : Iic s.height := ⟨a.val,ha.le.trans hδ⟩
  have hh := sound s (hs.trans hq₀) x y ha (ψ a) r (g.decides_mono (hs.trans (ext (i a))) (hψ a)) hr
  have eqn := hs.rows (⟨a.val,ha.le⟩ : Iic q.height) ⟨δ,show δ ≤ δ from le_rfl⟩ ha
  simp only [q,addLast,lt_irrefl,dif_neg] at eqn
  change s.rows x y ha = -χ a at eqn
  rw [eqn] at hh
  change -(rowClass (ψ a) - rowClass (v a)) = rowClass (res ha.le r) - rowClass (ψ a) at hh
  have he : rowClass (v a) = rowClass (res ha.le r) := by
    apply add_right_cancel (b := -rowClass (ψ a))
    calc
      _ = -(rowClass (ψ a) - rowClass (v a)) := by abel
      _ = _ := hh
      _ = _ := sub_eq_add_neg _ _
  rw [he]
  apply congrArg rowClass
  funext z
  simp only [res,f,dif_pos (z.prop.trans ha)]

end Threading
