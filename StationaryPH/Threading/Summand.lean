import StationaryPH.Threading.Valuation
import StationaryPH.Threading.Split

namespace Threading

open Set Cardinal Extraction
open scoped Cardinal
universe u
variable {κ : Cardinal.{u}} {A B : Type u} [AddCommGroup A] [AddCommGroup B] [Nontrivial B]
private abbrev K (κ : Cardinal) := κ.ord.toType

/-- A B-valued graph name for forcing with A-valued two-families. -/
abbrev CoefficientName (κ : Cardinal.{u}) (A B : Type u) [AddCommGroup A] :=
  Forcing.SubsetName (Approx (K κ) A) ((a : K κ) × Iio a × B)

def CoefficientName.Reads (g : CoefficientName κ A B) (p : Approx (K κ) A) (a : K κ) (r : Row a B) :=
  ∀ x, g.Forces p ⟨a,x,r x⟩

/-- Lemma 7.5. Every named trivializer for a nonzero direct summand has a dense set of violations
in the forcing for the whole coefficient group. -/
theorem CoefficientName.exists_violation (π : A →+ B) (σ : B →+ A) (hσ : Function.RightInverse σ π)
    (g : CoefficientName κ A B) (hκ : κ.IsRegular) (hu : ℵ₁ < κ) (p₀ : Approx (K κ) A)
    (total : ∀ p ≤ p₀, ∀ (a : K κ) (x : Iio a), ∃ q ≤ p, ∃ c, g.Forces q ⟨a,x,c⟩) :
    ∃ q ≤ p₀, ∃ (a b : Iic q.height) (hab : a.val < b.val) (f : Row a.val B) (r : Row b.val B),
      g.Reads q a.val f ∧ g.Reads q b.val r ∧
        rowClass (mapTwo π q.rows a b hab) ≠ rowClass (res hab.le r) - rowClass f := by
  classical
  by_contra bad
  let n : GraphName κ A := {z | (⟨z.1.1,z.1.2.1,π z.1.2.2⟩,z.2) ∈ g}
  have ntotal (p : Approx (K κ) A) (hp : p ≤ p₀) (a : K κ) (x : Iio a) :
      ∃ q ≤ p, ∃ c, n.Forces q ⟨a,x,c⟩ := by
    obtain ⟨q,hq,c,hc⟩ := total p hp a x
    refine ⟨q,hq,σ c,?_⟩
    change g.Forces q ⟨a,x,π (σ c)⟩
    rwa [hσ c]
  have sound (q : Approx (K κ) A) (hq : q ≤ p₀) (a b : Iic q.height) (hab : a.val < b.val)
      (f : Row a.val A) (r : Row b.val A) (hf : n.Decides q a.val f) (hr : n.Decides q b.val r) :
      rowClass (mapTwo π q.rows a b hab) = rowClass (res hab.le (π ∘ r)) - rowClass (π ∘ f) := by
    by_contra h
    exact bad ⟨q,hq,a,b,hab,π ∘ f,π ∘ r,hf,hr,h⟩
  let I := (ℵ₁ : Cardinal.{u}).ord.toType
  have hI : #I < κ := (mk_ord_toType _).trans_lt hu
  letI : NoMaxOrder I := Cardinal.noMaxOrder aleph0_lt_aleph_one.le
  have hu₀ := aleph0_lt_aleph_one.trans hu
  obtain ⟨e,d,dec,base,cut,gap,reads⟩ := n.deciding_paired_chain hκ hu₀ p₀ ntotal I hI
  let S := {x : K κ | ∀ i, e i < x}
  have hS : S.Nonempty := by
    obtain ⟨x,hx⟩ := exists_strict_bound hκ ((mk_range_le (f := e)).trans_lt hI)
    exact ⟨x,fun i => hx _ ⟨i,rfl⟩⟩
  let δ := wellFounded_lt.min S hS
  have below : ∀ i, e i < δ := wellFounded_lt.min_mem S hS
  have high (i : I) : (d i).condition.height < δ := by
    obtain ⟨j,hj⟩ := exists_gt i
    exact (gap i j hj).trans (below j)
  have covers (a : Iio δ) : ∃ i, a.val ≤ e i := by
    by_contra! h
    exact wellFounded_lt.not_lt_min _ _ (show a.val ∈ S from h) a.prop
  obtain ⟨v₀,hv₀,hn₀⟩ := exists_nontrivial_omegaOne.{u,u} (A := B)
  obtain ⟨v,hv,hn⟩ := nontrivial_of_cofinal e below covers v₀ hv₀ hn₀
  let i (a : Iio δ) := (covers a).choose
  have top (a : Iio δ) : a.val ≤ (d (i a)).condition.height := (covers a).choose_spec.trans (cut _)
  let ψ (a : Iio δ) := (reads (i a) ⟨a.val,(covers a).choose_spec⟩).choose
  have hψ (a : Iio δ) : n.Decides (d (i a)).condition a.val (ψ a) := (reads (i a) ⟨a.val,(covers a).choose_spec⟩).choose_spec
  obtain ⟨d₀,he₀,hd⟩ := Paired.lower_at d dec δ (fun j => (high j).le)
  let inc : Iio δ ⊆ Iic d₀.condition.height := fun a ha => (show a < δ from ha).le.trans_eq he₀.symm
  let φ := restrictTwo inc d₀.condition.rows
  let w := restrictOne inc d₀.rows
  have hw : Trivializes φ w := fun _ _ h => d₀.thread _ _ h
  have agree (a b : Iio δ) (hab : a.val < b.val) (j : I) (hb : b.val ≤ (d j).condition.height) :
      φ a b hab = (d j).condition.rows ⟨a.val,hab.le.trans hb⟩ ⟨b.val,hb⟩ hab :=
    (hd j).condition.rows ⟨a.val,hab.le.trans hb⟩ ⟨b.val,hb⟩ hab
  have projected : Trivializes (mapTwo π φ) (mapOne π ψ) := by
    intro a b hab
    let j := max (i a) (i b)
    have h₁ := (dec (le_max_left (i a) (i b))).condition
    have h₂ := (dec (le_max_right (i a) (i b))).condition
    let hb := (top b).trans h₂.height
    change rowClass (π ∘ φ a b hab) = _
    rw [agree a b hab j hb]
    exact sound _ (base j) ⟨a.val,hab.le.trans hb⟩ ⟨b.val,hb⟩ hab (ψ a) (ψ b) (n.decides_mono h₁ (hψ a)) (n.decides_mono h₂ (hψ b))
  let χ := correct π σ w (mapOne π ψ) v
  have hχ := correct_thread π σ φ w (mapOne π ψ) v hw projected hv
  let q : Approx (K κ) A := ⟨δ,addLast φ χ,(addLast_coherent_iff φ hw.coherent χ).mpr hχ⟩
  have ext (j : I) : q ≤ (d j).condition := by
    refine ⟨(high j).le,fun a b hab => ?_⟩
    have hb := b.prop.trans_lt (high j)
    simpa only [q,addLast,dif_pos hb] using agree ⟨a.val,hab.trans hb⟩ ⟨b.val,hb⟩ hab j b.prop
  haveI : Nonempty I := mk_ne_zero_iff.mp ((aleph0_pos.trans aleph0_lt_aleph_one).trans_eq (mk_ord_toType _).symm).ne'
  have hq₀ := (ext (Classical.arbitrary I)).trans (base _)
  obtain ⟨s,hs,hr⟩ := n.decide_through hκ hu₀ p₀ ntotal q hq₀ δ
  obtain ⟨r,hr⟩ := hr ⟨δ,le_refl δ⟩
  let f (x : K κ) := if hx : x < δ then π (r ⟨x,hx⟩) else 0
  apply hn f
  intro a
  have ha : a.val < δ := a.prop
  have hδ : δ ≤ s.height := hs.height
  let y : Iic s.height := ⟨δ,hδ⟩
  let x : Iic s.height := ⟨a.val,ha.le.trans hδ⟩
  have hh := sound s (hs.trans hq₀) x y ha (ψ a) r (n.decides_mono (hs.trans (ext (i a))) (hψ a)) hr
  have eqn := hs.rows (⟨a.val,ha.le⟩ : Iic q.height) ⟨δ,le_refl δ⟩ ha
  simp only [q,addLast,lt_irrefl,dif_neg] at eqn
  change s.rows x y ha = -χ a at eqn
  have he : mapTwo π s.rows x y ha = v a - (π ∘ ψ a) := by
    funext z
    change π (s.rows x y ha z) = _
    rw [eqn,Pi.neg_apply,map_neg,project_correct π σ hσ]
    change -(π (ψ a z) - v a z) = v a z - π (ψ a z)
    abel
  rw [he] at hh
  change rowClass (v a) - rowClass (π ∘ ψ a) = rowClass (res ha.le (π ∘ r)) - rowClass (π ∘ ψ a) at hh
  have he' : rowClass (v a) = rowClass (res ha.le (π ∘ r)) := sub_left_inj.mp hh
  rw [he']
  apply congrArg rowClass
  funext z
  simp only [res,f,dif_pos (z.prop.trans ha),Function.comp_apply]

end Threading
