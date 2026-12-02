import StationaryPH.Collapse.Levels

namespace Collapse

open Set Cardinal Threading
universe u
variable {μ κ : Cardinal.{u}} {A : Type u} [AddCommGroup A]
private abbrev I (μ : Cardinal) := μ.ord.toType
private abbrev K (κ : Cardinal) := κ.ord.toType
variable {hμ : ℵ₀ ≤ μ} {hκ : κ.IsRegular} {hm : μ ≤ κ}

private theorem cut_eq {d p : Paired (K κ) A} (h : d ≤ p) {η : K κ} (he : η = p.condition.height) :
    d.cut (he.le.trans h.condition.height) = p := by subst η; exact Paired.cut_eq_of_le h

private theorem history_node {a : I μ} (H : (levels (A := A) hμ hκ hm).History a) (c : K κ) :
    ∃ t : (levels (A := A) hμ hκ hm).Fiber H, t.val.seq ⟨a,le_refl a⟩ = c := by
  classical
  let s (x : Iic a) := if h : x.val < a then
    (H.val ⟨x.val,h⟩).seq ⟨x.val,le_refl x.val⟩ else c
  have hs (j : Iio a) : Tree.cutSeq j.prop.le s = (H.val j).seq := by
    funext x
    let i : Iio a := ⟨x.val,(show x.val ≤ j.val from x.prop).trans_lt j.prop⟩
    have he := congrArg (fun t : Level (A := A) hμ hκ hm i.val => t.seq ⟨x.val,le_refl x.val⟩) (H.prop i j x.prop)
    change (if h : x.val < a then _ else _) = _
    rw [dif_pos (show x.val < a from i.prop)]
    exact he.symm
  have hd : Antitone (fun j : Iio a => (H.val j).pair) := by
    intro j k h
    have he := congrArg (fun t : Level (A := A) hμ hκ hm j.val => t.pair) (H.prop j k h)
    rw [← he]
    exact Paired.le_cut _ ((heightOf_cut hμ hκ hm h (H.val k).seq).trans_eq (H.val k).eq_height.symm)
  let η := heightOf hμ hκ hm s
  have bound (j : Iio a) : (H.val j).pair.condition.height ≤ η := by
    rw [(H.val j).eq_height,← hs j]
    exact heightOf_cut hμ hκ hm _ _
  obtain ⟨d,hdη,hdall⟩ := Paired.lower_at (fun j : Iio a => (H.val j).pair) hd η bound
  let node : Level (A := A) hμ hκ hm a := ⟨s,d,hdη⟩
  have branch : (levels (A := A) hμ hκ hm).history node = H := by
    apply Subtype.ext
    funext j
    apply Level.ext (hs j)
    exact cut_eq (hdall j) ((congrArg (heightOf hμ hκ hm) (hs j)).trans (H.val j).eq_height.symm)
  exact ⟨⟨node,branch⟩,dif_neg (lt_irrefl a)⟩

/-- Each branch on all levels below a has κ immediate choices at a, including when a is a limit. -/
theorem levels_fiberCard (hu : ℵ₀ < κ) (hp : κ ^< κ ≤ κ) (hA : #A ≤ κ) (a : I μ)
    (H : (levels (A := A) hμ hκ hm).History a) : #((levels (A := A) hμ hκ hm).Fiber H) = #(K κ) := by
  let F := (levels (A := A) hμ hκ hm).Fiber H
  let top (t : F) := t.val.seq ⟨a,le_refl a⟩
  have surj : Function.Surjective top := history_node H
  refine le_antisymm ?_ (mk_le_of_surjective surj)
  let f (t : F) : K κ × Paired (K κ) A := (top t,t.val.pair)
  have inj : Function.Injective f := by
    intro t s he
    apply Subtype.ext
    apply Level.ext _ (congrArg Prod.snd he)
    funext x
    rcases lt_or_eq_of_le (show x.val ≤ a from x.prop) with h | h
    · let j : Iio a := ⟨x.val,h⟩
      exact congrArg (fun z : (levels (A := A) hμ hκ hm).History a => (z.val j).seq ⟨x.val,le_refl x.val⟩) (t.prop.trans s.prop.symm)
    · have hx : x = (⟨a,le_refl a⟩ : Iic a) := Subtype.ext h
      subst x
      exact congrArg Prod.fst he
  exact (mk_le_of_injective inj).trans (by simp only [mk_prod,lift_id,Paired.cardinal hu hp hA,mk_ord_toType,mul_eq_self hu.le]; rfl)

end Collapse
